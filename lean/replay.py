"""Replay a Lean proof from source with no previously compiled project modules.

This script is optional. Only the Lean source files, Lean and mathlib are
needed to check the theorem. To use the ordinary Lake build see README.md.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
IMPORT = re.compile(r'^import\s+([A-Za-z0-9_.]+)\s*$', re.M)


def relative(name: str, suffix: str) -> Path:
    return Path(*name.split('.')).with_suffix(suffix)


def dependencies(name: str, graph: dict[str, set[str]]) -> None:
    if name in graph:
        return
    path = ROOT / relative(name, '.lean')
    src = path.read_text(encoding="utf-8")
    direct = set(IMPORT.findall(src))
    local = {item for item in direct if not item.startswith('Mathlib.')}
    graph[name] = local
    for item in sorted(local):
        dependencies(item, graph)


def job(name: str, out: Path, env: dict[str, str], args: argparse.Namespace):
    begin = time.monotonic()
    target = out / relative(name, '.olean')
    target.parent.mkdir(exist_ok=True, parents=True)
    src = relative(name, '.lean')
    flags = [] if args.allow_warnings else ['-DwarningAsError=true']
    command = ['lean', '-s32768', f'-j{args.threads}', *flags, '-o', str(target), str(src)]
    result = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding='utf-8', errors='replace')
    return result.returncode, result.stdout, time.monotonic() - begin


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packages', type=Path, default=ROOT/'.lake/packages',
                        help='directory of prebuilt Lake packages from the included manifest')
    parser.add_argument('--jobs', type=int, default=2, help='maximum simultaneous Lean processes')
    parser.add_argument('--threads', type=int, default=2, help='per-process Lean threads')
    parser.add_argument('--out', type=Path, help='new directory for isolated outputs and logs')
    parser.add_argument('--fresh', action='store_true',
                        help='also run leanchecker --fresh on the result, including imported libraries')
    parser.add_argument('--allow-warnings', action='store_true')
    parser.add_argument('--target', default='AllResults', help='root module for this run')
    args = parser.parse_args()
    if args.jobs < 1 or args.threads < 1 or not re.fullmatch(r'[A-Za-z][A-Za-z0-9_.]*', args.target):
        parser.error('Invalid job count, thread count or module name')
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8')
    manifest = json.loads((ROOT/'lake-manifest.json').read_text(encoding='utf-8'))
    tree = args.packages.resolve()
    paths = [tree/p['name']/'.lake/build/lib/lean' for p in manifest['packages']]
    if not (tree/'mathlib/.lake/build/lib/lean/Mathlib').is_dir():
        parser.error('Missing prebuilt mathlib. See the preparation step in README.md')
    if args.out:
        out = args.out.resolve()
        out.mkdir(parents=True, exist_ok=False)
    else:
        out = Path(tempfile.mkdtemp(prefix='fonollosa-'))
    print('Isolated output and logs in', out, flush=True)
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join(map(str, [out, *paths]))
    env['LEAN_NUM_THREADS'] = str(args.threads)
    print(subprocess.check_output(['lean', '--version'], cwd=ROOT, env=env,
                                  text=True, encoding='utf-8').strip())
    graph = {}
    dependencies(args.target, graph)
    hashes = {}
    for name in sorted(graph):
        src = relative(name, '.lean')
        hashes[src.as_posix()] = hashlib.sha256((ROOT/src).read_bytes()).hexdigest()
    (out/'sources.json').write_text(json.dumps(hashes, indent=2)+'\n', encoding='utf-8')
    todo = set(graph)
    done = set()
    errors = set()
    start = time.monotonic()
    elapsed = {}
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        running = {}
        while todo or running:
            free = args.jobs - len(running)
            ready = sorted(k for k in todo if graph[k] <= done)
            for k in ready[:free]:
                todo.remove(k)
                running[pool.submit(job, k, out, env, args)] = k
            if not running:
                break
            for proc in cf.wait(running, return_when=cf.FIRST_COMPLETED)[0]:
                k = running.pop(proc)
                code, output, sec = proc.result()
                elapsed[k] = round(sec, 3)
                (out/(k+'.log')).write_text(output, encoding='utf-8')
                if code == 0:
                    done.add(k)
                else:
                    errors.add(k)
                if output and (code != 0 or 'warning' in output or k == args.target):
                    print(output.rstrip())
                print(f'[{len(done)}/{len(graph)}] {k} {"OK" if not code else "FAILED"}'
                      f' ({sec:.1f} s)', flush=True)
    total = time.monotonic() - start
    (out/'seconds.json').write_text(json.dumps(elapsed, indent=2)+'\n', encoding='utf-8')
    if todo or errors:
        print('Failed modules', sorted(errors), '\nBlocked', sorted(todo), flush=True)
        return 1
    print(f'Checked all {len(done)} modules in {total:.1f} s', flush=True)
    if args.fresh:
        start = time.monotonic()
        subprocess.run(['leanchecker', '-v', '--fresh', args.target], check=True,
                       cwd=ROOT, env=env)
        print(f'Fresh kernel replay passed in {time.monotonic()-start:.1f} s', flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
