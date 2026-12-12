"""Run external kernels on a Lean 4.33.1 proof export.

Supply the already built lean4export executable and the checker directory.
This script is supplementary. It does not install or download software.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

MAIN = ['Fonollosa.' + name for name in (
    'minimum_modulus', 'least_modulus', 'min_modulus', 'lower_bound',
    'classification', 'injective_classification', 'eleven')]
MORE = ['Fonollosa.' + name for name in (
    'spectrum', 'optimal_sets', 'optimal_count', 'admissible_count', 'eleven_count',
    'prescribed_pair', 'every_pair', 'optimal_pair', 'count_all', 'pair_all', 'every_pair_all',
    'cycles_coprime', 'cycle_affine', 'cycle_spacing', 'cycle_bound', 'unique_cycle', 'cycle_length')]
CHECKS = ['StatementReferee.' + name for name in (
    'publicLowerBound', 'canonicalAttainment', 'paperMinimum', 'multisetMinimum',
    'boundaryFive')] + ['Referee.exact_minimum']
AXIOMS = ['Classical.choice', 'Quot.sound', 'propext']
KERNELS = ['nanoda_bin', 'con-ron', 'con-leche']


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for buf in iter(lambda: f.read(1024*1024), b''):
            h.update(buf)
    return h.hexdigest()


def inspect(path, targets):
    """Check that the requested declarations, cases and exactly three axioms occur."""
    names = {0: ''}
    axioms = set()
    theorems = set()
    with path.open('rb') as f:
        source = json.loads(next(f))['meta']
        for row in f:
            if row.startswith(b'{"in":'):
                obj = json.loads(row)
                e = obj.get('str', obj.get('num'))
                pre = names[e['pre']]
                tail = e['str'] if 'str' in e else str(e['i'])
                names[obj['in']] = (pre+'.' if pre else '') + tail
            elif row.startswith(b'{"axiom":'):
                obj = json.loads(row)['axiom']
                axioms.add(names[obj['name']])
            elif row.startswith(b'{"thm":'):
                obj = json.loads(row)['thm']
                theorems.add(names[obj['name']])
    if sorted(axioms) != AXIOMS:
        raise ValueError(f'exported axiom list {sorted(axioms)}')
    cases = {f'FormalLayers.case{i:02d}' for i in range(6,100)}
    missing = (set(targets) | cases) - theorems
    if missing:
        raise ValueError(f'missing theorems {sorted(missing)}')
    return dict(header=source, theorems=len(theorems), axioms=sorted(axioms), cases=len(cases))


def report(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2)+'\n', encoding='utf-8')


def run():
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8', errors='backslashreplace')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exporter', type=Path)
    parser.add_argument('--bin', type=Path, required=True, help='external kernel directory')
    parser.add_argument('--out', type=Path, required=True, help='new output directory')
    parser.add_argument('--build', type=Path, help='isolated Lean build output')
    parser.add_argument('--packages', type=Path, help='prebuilt package tree')
    parser.add_argument('--root', default='AllResults')
    parser.add_argument('--add', action='append', default=[], help='additional declaration to export')
    parser.add_argument('--input', type=Path, help='recheck the exact bytes of an existing export')
    parser.add_argument('--jobs', type=int, default=3)
    parser.add_argument('--kernel', action='append', choices=KERNELS)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('positive job count required')
    roots = (MAIN if args.root == 'Fonollosa' else MAIN + MORE + CHECKS) + args.add
    env = os.environ.copy()
    env.update(RAYON_NUM_THREADS=str(args.jobs), LEAN_NUM_THREADS=str(args.jobs),
               RUST_MIN_STACK='268435456')
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    state = dict(module=args.root, target_theorems=roots, kernels={})
    meta = out/'verification.json'
    if args.input:
        path = args.input.resolve()
    else:
        if not args.exporter:
            parser.error('missing --exporter')
        if args.build:
            if not args.packages:
                parser.error('supply --packages together with --build')
            dirs = [args.build.resolve()] + [
                p/'.lake/build/lib/lean' for p in sorted(args.packages.resolve().iterdir())
                if p.is_dir()]
            env['LEAN_PATH'] = os.pathsep.join(map(str, dirs))
        lean_bin = Path(subprocess.check_output(['lean','--print-prefix'], text=True).strip())/'bin'
        env['PATH'] = str(lean_bin) + os.pathsep + env['PATH']
        path = out/'proof.ndjson'
        exe = args.exporter.resolve()
        state['exporter_sha256'] = digest(exe)
        command = [str(exe), args.root, '--', *roots]
        start = time.monotonic()
        print('Exporting', len(roots), 'theorems', flush=True)
        with path.open('xb') as f:
            subprocess.run(command, env=env, stdout=f, check=True)
        state['export_seconds'] = round(time.monotonic()-start, 3)
    state.update(sha256=digest(path), size=path.stat().st_size, **inspect(path, roots))
    print(state['sha256'], state['size'], 'bytes,', state['theorems'], 'theorems,',
          state['cases'], 'case proofs,', state['axioms'], flush=True)
    report(meta, state)
    suffix = '.exe' if os.name == 'nt' else ''
    result = 0
    for name in args.kernel or KERNELS:
        exe = (args.bin/(name+suffix)).resolve()
        cmd = [str(exe)]
        if name == 'nanoda_bin':
            settings = dict(export_file_path=str(path), use_stdin=False,
                            num_threads=args.jobs, stack_size_bytes=268435456,
                            permitted_axioms=AXIOMS, unpermitted_axiom_hard_error=True,
                            nat_extension=True, string_extension=True,
                            pp_declars=['Fonollosa.minimum_modulus','Fonollosa.classification'],
                            pp_to_stdout=True, pp_options=dict(proofs=False,width=100),
                            print_success_message=True)
            report(out/'nanoda.json', settings)
            cmd.append(str(out/'nanoda.json'))
        else:
            cmd.extend(['--verified',f'--jobs={args.jobs}','--progress=1000',str(path)])
        if digest(path) != state['sha256']:
            raise ValueError('export changed during verification')
        print('Running', name, flush=True)
        start = time.monotonic()
        log = out/(name+'.log')
        with log.open('wb') as f:
            proc = subprocess.run(cmd, env=env, stdout=f, stderr=subprocess.STDOUT)
        elapsed = round(time.monotonic()-start, 3)
        state['kernels'][name] = dict(exit=proc.returncode, seconds=elapsed,
            sha256=digest(exe), log_sha256=digest(log), jobs=args.jobs)
        report(meta, state)
        print(name, 'exit', proc.returncode, 'time', elapsed, flush=True)
        print(log.read_text(encoding="utf-8", errors="replace")[-950:].strip(), flush=True)
        if proc.returncode:
            result = 1
    if state['sha256'] != digest(path):
        raise ValueError('export changed during verification')
    return result


if __name__ == '__main__':
    sys.exit(run())
