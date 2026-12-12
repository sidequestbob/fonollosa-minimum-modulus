# Fonollosa's minimum-modulus conjecture

Lean 4 verification for *Fonollosa's minimum-modulus conjecture for unique multiset sums* by Robert Renneson.

[Main theorem](lean/Fonollosa.lean#L60-L65) · [Axiom report](axioms.txt) · [Proof guide](lean/README.md) · [Original conjecture](https://arxiv.org/abs/2607.08366)

Let $A$ be a set of $n$ elements of the cyclic group $\mathbb Z/M\mathbb Z$. Suppose the only multiset of $n$ elements of $A$ with sum $\sum_{a\in A}a$ uses each element once. What is the smallest possible $M$?

For every $n\ge 2$, the minimum is

$$m(n)=2^n-2^{\lfloor\log_2 n\rfloor}.$$

[José A. R. Fonollosa](https://github.com/jarfo/min-modulus) established the minimum for the particular labels $2^i-1$ and proposed the lower bound for arbitrary labels in Conjecture 1. The proof here quantifies over **all choices of labels**. At the minimum, every valid set is a translate of a unit multiple of the first $n$ powers of two. For instance, $m(11)=2040$ and there are exactly 1,044,480 optimal sets.

## Reproduce the proof

Install [elan](https://github.com/leanprover/elan) and Git. To check a fresh copy, run

~~~sh
git clone https://github.com/sidequestbob/fonollosa-minimum-modulus.git
cd fonollosa-minimum-modulus/lean
lake exe cache get
lake build
lake env lean -s32768 AllResults.lean
~~~

The [toolchain](lean/lean-toolchain) selects Lean 4.33.1. The [manifest](lean/lake-manifest.json) pins mathlib at [`0df444a`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and fixes the other dependencies. The initial download and build can take substantial time and memory. The [proof guide](lean/README.md) gives a low-concurrency build and instructions for independent kernel checks.

For an additional replay starting with an empty Lean kernel environment, run the following in `lean/` after the build.

~~~sh
lake env leanchecker -v --fresh AllResults
~~~

## Verified statements

The [main statement](lean/Fonollosa.lean) uses ordinary natural-number multiplicities and no project-defined predicates. Here `Nat.log 2 n` is the integer part of the base-two logarithm.

~~~lean
theorem minimum_modulus (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {M : ℕ | 2 ≤ M ∧ ∃ f : Fin n → ZMod M,
      ∀ w : Fin n → ℕ, (∑ i, w i) = n →
        (∑ i, w i • f i) = (∑ i, f i) → ∀ i, w i = 1}
      (2^n - 2^(Nat.log 2 n)) :=
  (coefficient_least_iff n hn).mpr (least_modulus n hn)
~~~

If two labels coincide, moving one occurrence from one index to the other violates uniqueness. This explains why injectivity follows without an extra hypothesis.

The first 24 declarations below belong to the `Fonollosa` namespace. The five declarations in the penultimate row belong to `StatementReferee`. The final six declarations compare the theorem with other formulations and check a boundary case.

| Mathematical content | Lean declarations | Source |
|---|---|---|
| Minimum and lower bound in indexed and set formulations | `minimum_modulus`, `least_modulus`, `lower_bound`, `min_modulus` | [Fonollosa](lean/Fonollosa.lean) |
| Classification below $2^n$ for $n\ge 6$ and reduction to injective doubling | `classification`, `injective_classification` | [Fonollosa](lean/Fonollosa.lean) |
| Minimum and number of optimizers when $n=11$ | `eleven`, `eleven_count` | [Fonollosa](lean/Fonollosa.lean), [Extremizers](lean/Extremizers.lean) |
| Possible orders, extremizers and counts | `spectrum`, `optimal_sets`, `optimal_count`, `admissible_count` | [Extremizers](lean/Extremizers.lean) |
| Prescribed pairs at the minimum or for $n\ge6$ | `prescribed_pair`, `every_pair`, `optimal_pair` | [Pairs](lean/Pairs.lean) |
| Counts and pair criteria at every feasible order below $2^n$, including the exceptions | `count_all`, `pair_all`, `every_pair_all` | [Enumeration](lean/Enumeration.lean) |
| Doubling cycles, coprimality, rigidity, bounds and uniqueness | `cycles_coprime`, `cycle_affine`, `cycle_spacing`, `cycle_bound`, `unique_cycle`, `cycle_length` | [Structure](lean/Structure.lean) |
| Sorted representatives, explicit construction, multisets and the exception at $n=5$ | `publicLowerBound`, `canonicalAttainment`, `paperMinimum`, `multisetMinimum`, `boundaryFive` | [Statements](lean/Audit/Statements.lean) |
| Exact minimum with the floor specified by inequalities | `Referee.exact_minimum` | [Multisets](lean/Audit/Multisets.lean) |

### Axiom dependencies and scope

[AllResults.lean](lean/AllResults.lean) runs `#print axioms` on all 30 declarations. Each reports exactly **`propext`, `Classical.choice` and `Quot.sound`**. The [recorded output](axioms.txt) lists each result separately. To check a new run against this list, use Python 3.11 or later in `lean/`.

~~~sh
lake env lean -s32768 AllResults.lean | python -I -B ../scripts/check_axioms.py
~~~

The proof spans 284 Lean modules. It includes the 94 finite cases for $6\le n\le99$. No Python script, numerical optimizer or external certificate is needed by Lean. The extension test in Proposition 10.3 and the formula for individual pair frequencies are deductions in the manuscript outside the formal statements.

The seven results in [Fonollosa.lean](lean/Fonollosa.lean) passed a separate fresh kernel replay in the core development. Nanoda and con-ron in verified mode accepted the core proof export. Exporting those seven results from this expanded development produced the same SHA-256 digest, `78cc78470e3f4361c71991de1857ebd1c6e787a5f0912e5a9112fdd6cb7b6a91`. That external check covers the seven core results only.

## Exact arithmetic

From the repository root, run these additional checks with Python 3.11 or later and the standard library.

~~~sh
python -I -B checks/verify.py
python -I -B checks/tables.py
python -I -B audit/run.py --compare
~~~

The first command checks the small cases, graph bounds and [94 certificates](checks/layers.json) by exact arithmetic. The second reproduces the worked examples, including all 2,039 nonzero differences modulo 2040. The third constructs the inequalities a second way, compares all 56,929 rows and rechecks the 35,900 nonzero multipliers. It writes local reports under `audit/`.

The [GitHub workflow](.github/workflows/verify.yml) runs the arithmetic checks on pushes and pull requests. Its manual run also rebuilds the Lean project and audits the 30 axiom reports, with a choice of whether to run the additional kernel replay. The SHA-256 manifests cover the original proof and verification files.

## Authorship and citation

Robert Renneson initiated and directed the project. His disclosure in the accompanying manuscript reads

> I initiated and directed this project. GPT-6.3 Astra (OpenAI), through ChatGPT and Codex, developed the mathematical arguments, wrote the manuscript, formalized the main results in Lean 4, and implemented the computational checks. I have not personally verified the mathematical arguments or their formalization. Section 12 describes the scope of the machine verification.

The manuscript is distributed separately. To cite the verification software, use [CITATION.cff](CITATION.cff) and identify the release or full commit that you checked. The verification repository is distributed under the [Apache License 2.0](LICENSE).
