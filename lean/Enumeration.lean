import Extremizers
import Pairs
import FormalOptimum.Boundary

/-!
# Counting and extending a pair at every admissible order

All counts are counts of distinct unordered subsets of the indicated
cyclic group. Two small parameter pairs have orbits beyond the two
uniform families.
-/

namespace Fonollosa
open Finset Research.Modulus
variable {M n j : ℕ}

/-- The exact number of sets at every feasible order below 2^n.
At n=2 it is just the total number of two-element subsets. -/
theorem count_all (hn : 2 ≤ n) (pos : 0 < M) (eq : M + 2^j = 2^n) (small : 2^j ≤ n) :
    Nat.card {A : Finset (ZMod M) // A.card = n ∧ Valid A} =
    if n = 2 then M*(M-1)/2 else
      (if j = 0 then M*M.totient/n else M*M.totient) +
      (if j = 1 ∧ Even n then M*M.totient/(n-1) else 0) +
      (if n = 4 ∧ j = 0 then M*M.totient else
        if n = 5 ∧ j = 1 then 4*(M*M.totient) else 0) :=
  FormalOptimum.count_uniform hn pos eq small

/-- Distinct labels extend to a valid set exactly under this condition.
The exceptional parameters are (n,M) = (4,15) and (5,30). -/
theorem pair_all (hn : 2 ≤ n) (pos : 0 < M) (eq : M + 2^j = 2^n) (small : 2^j ≤ n)
    {x y : ZMod M} (ne : x ≠ y) :
    (∃ A : Finset (ZMod M), A.card = n ∧ Valid A ∧ x ∈ A ∧ y ∈ A) ↔
      (n = 4 ∧ j = 0 ∨ n = 5 ∧ j = 1) ∨
      ∃ t s : ℕ, t ≤ j ∧ s ∣ n-j ∧ 0 < s ∧ M.gcd (x-y).val = 2^t*(2^s-1) :=
  FormalOptimum.pair_uniform hn pos eq small ne

/-- Exact characterization of when every prescribed pair extends. -/
theorem every_pair_all (hn : 2 ≤ n) (pos : 0 < M)
    (eq : M + 2^j = 2^n) (small : 2^j ≤ n) :
    (∀ x y : ZMod M, x ≠ y →
      ∃ A : Finset (ZMod M), A.card = n ∧ Valid A ∧ x ∈ A ∧ y ∈ A) ↔
      (n = 4 ∧ j = 0 ∨ n = 5 ∧ j = 1) ∨
        2^(n-j)-1 = 1 ∨ Nat.Prime (2^(n-j)-1) :=
  FormalOptimum.cover_uniform hn pos eq small

#print axioms count_all
#print axioms pair_all
#print axioms every_pair_all
end Fonollosa
