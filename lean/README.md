# Fonollosa’s minimum-modulus conjecture in Lean

This source distribution contains the lower bound and attainment for every integer $n\ge2$. The group is $\mathbb Z/M\mathbb Z$. The required uniqueness is among *all* multisets of $n$ labels, including words with repeated or missing labels. The least feasible order is

$$2^n-2^{\lfloor\log_2 n\rfloor}.$$

## Entry points

* [Fonollosa.lean](Fonollosa.lean) is the main proof. In particular, `Fonollosa.minimum_modulus` states an `IsLeast` theorem using natural coefficients on `Fin n`. The target type contains no project definitions. `Fonollosa.min_modulus` is the lower bound in the public finset formulation with explicit modular multiplication. `Fonollosa.least_modulus` includes existence at the claimed bound. `Fonollosa.classification` treats every valid set for $n\ge6$ at $0<M<2^n$. `Fonollosa.eleven` specializes the minimum to 2040.
* [Extremizers.lean](Extremizers.lean) derives the exact set of possible moduli below $2^n$ for every $n\ge2$, the unique optimal orbit, and its size. For $n\ge6$ it also gives the count at every admissible order below $2^n$. All these results use the main theorem.
* [Pairs.lean](Pairs.lean) gives a necessary and sufficient gcd criterion for two specified distinct labels to lie in the same optimal set.
* [Enumeration.lean](Enumeration.lean) extends the counts and the prescribed-pair criterion to all feasible orders below $2^n$ for every $n\ge2$. The two exceptional orders are $(n,M)=(4,15),(5,30)$.
* [Structure.lean](Structure.lean) shows that the lengths of distinct doubling cycles in a valid set are coprime at any positive modulus. It proves a quotient packing bound and affine rigidity. Below $2^n$, with $M>2$, there is exactly one nontrivial cycle.
* [Audit/Statements.lean](Audit/Statements.lean) and [Audit/Multisets.lean](Audit/Multisets.lean) are two independently written checks of the statement. They include sorted integer representatives, the explicit labels $2^i-1$, an equivalent formulation using literal multisets, and the same exact minimum with the floor specified by inequalities. One check proves that the two-family classification cannot just be extended to $n=5$.
* [AllResults.lean](AllResults.lean) imports the results and prints their axiom dependencies. The two audit files and the optional corollaries are downstream of the main proof.

## Checking the release

Use the supplied `lean-toolchain` with elan, Lean 4.33.1 and the pinned mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From a new directory containing the extracted files, prepare dependencies using Lake.

```text
lake exe cache get
```

Lake may download the dependencies and mathlib build cache. Keep the included manifest. An ordinary Lake build and kernel replay use the following commands.

```text
lake build
lake env leanchecker -v --fresh AllResults
```

For a source rebuild with limited concurrency, Python 3.10 or later and the standard library suffice to run this alternative after preparing the same dependencies.

```text
python -I -B replay.py --jobs 2 --threads 2 --fresh
```

The script creates a fresh output directory and prints its path. It reads no prior project build and treats warnings as errors by default. It writes one compiler log per module and records the source hashes and timings. Use `--out DIRECTORY` to specify a new directory. Use `--packages DIRECTORY` to point directly to a prebuilt Lake package tree matching the manifest, for example on an offline machine. Use `--target Fonollosa` to check only the main proof and its dependencies. The arithmetic modules can take appreciable time and memory. Lower `--jobs` if necessary. Direct compiler calls use `-s32768` for stack space.

A successful check of the public statements reports only `propext`, `Classical.choice` and `Quot.sound`. The axiom list alone cannot catch stale compiled dependencies. Rebuilding in a clean directory and running `leanchecker --fresh` are separate checks. The latter replays the safe nonpartial declarations of the imported environment with Lean's own kernel starting from an empty environment. It shares the kernel implementation with the compiler.

## Optional external checks

[external.py](external.py) exports the proof terms from an isolated build and runs selected [external Lean kernels](https://lean-lang.org/doc/reference/latest/External-Kernels/). It checks that every requested theorem and all 94 case proofs are present and that the only axioms are the three listed above. The tools must already be installed. The original checks used [lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) built with Lean 4.33.1 and the external checkers shipped with [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0). The checker binaries read the text export in format 3.1.0. They do not load Lean object files.

After replay, supply the directory printed by the runner as BUILD, the path to the lean4export executable as EXPORTER, and the directory of the external checker binaries as CHECKERS. Use a new directory for each run.

~~~text
python -I -B external.py --build BUILD --packages .lake/packages --exporter EXPORTER --bin CHECKERS --out external-1 --root Fonollosa --kernel nanoda_bin --jobs 2
python -I -B external.py --input external-1/proof.ndjson --bin CHECKERS --out external-2 --root Fonollosa --kernel con-ron --jobs 2
~~~

Both commands check the same export of seven main results. For an export of all 30 results, use AllResults as the root in both commands and the corresponding build. The checkers can need substantial memory. The Nanoda configuration requests two workers for the example and gives each a larger stack. On Windows, using a single worker can exhaust the main thread’s stack. The checker logs and summary with hashes appear in the requested output directory.

## Proof map

| Modules | Role |
|---|---|
| `Research`, `ModulusFurther`, `BinaryOrbit`, `ExchangePacking`, `EndpointWitnesses`, `AntipodalTransfer` | Definitions and elementary lemmas retained from the research archive |
| `FormalReduction` | Binary carrying, preservation under projection, rigidity of lifts, small cases and continuation of four consecutive labels |
| `FormalRows` | Bounds for signed subset relations by weighted permutation counts |
| `FormalCuts` | The complementary-cut graph inequality and its polynomial sign proofs |
| `FormalCenters` | Short paths, center sizes, and the contradiction for $n\ge100$ |
| `FormalExchange` | Exchange classes, ranks and the relationships between rows |
| `FormalDomains` | Restrictions and exclusions for two simultaneous centers |
| `FormalLayers` | Pivot counts and exact contradictions in the 94 sizes $6\le n\le99$, plus the indexed coefficient equivalence |
| `FormalSteps` | Connection between the combinatorial structure, the inequalities and the simultaneous centers |
| `FormalOptimum` | Spectrum, affine orbit counts, prescribed pairs and doubling cycles |

The finite arguments are Lean proofs, including all certificate evaluations. There is no dependency on an optimizer, a Python computation, a conjecture from another repository, or files outside this distribution and the listed Lean dependencies. The auxiliary Python runner only schedules compiler processes. The distributed mathematical source contains no admissions, custom axioms or native proof shortcuts.

The [original paper](https://arxiv.org/abs/2607.08366) gives the upper construction and states the conjecture.

### Robert Renneson on the use of AI

> I initiated and directed this project. GPT-6.3 Astra (OpenAI), through ChatGPT and Codex, developed the mathematical arguments, wrote the manuscript, formalized the main results in Lean 4, and implemented the computational checks. I have not personally verified the mathematical arguments or their formalization. Section 12 describes the scope of the machine verification.
