import FormalOptimum.AllCounts

/-!
# Consequences of the minimum-modulus theorem

This separate file is downstream of the main proof in Fonollosa.lean.
The counts are for distinct unordered subsets of a fixed cyclic group.
-/

namespace Fonollosa
open Finset Research.Modulus
open scoped Classical

variable {M n j : ℕ}

/-- The entire spectrum below the cube, including n = 2, 3, 4, 5. -/
theorem spectrum (hn : 2 ≤ n) (pos : 0 < M) (short : M < 2^n) :
    (∃ A : Finset (ZMod M), A.card = n ∧ Valid A) ↔
      ∃ j : ℕ, M + 2^j = 2^n ∧ 2^j ≤ n :=
  FormalOptimum.spectrum hn pos short

/-- All extremizers in the original cyclic group. -/
theorem optimal_sets (hn : 2 ≤ n) (eq : M = 2^n - 2^(Nat.log 2 n))
    (A : Finset (ZMod M)) :
    (A.card = n ∧ Valid A) ↔ ∃ u v : ZMod M, IsUnit u ∧
      ((range n).image (fun i => (2 : ZMod M)^i)).image (fun x => u*x+v) = A :=
  FormalOptimum.optimal_iff hn eq

/-- Each unit and translation gives a different extremizer for n ≥ 3. -/
theorem optimal_count (hn : 2 ≤ n) (eq : M = 2^n - 2^(Nat.log 2 n)) :
    Nat.card {A : Finset (ZMod M) // A.card = n ∧ Valid A} =
      if n = 2 then 1 else M*M.totient := by
  by_cases two : n = 2
  · subst n
    have e : M = 2 := eq.trans (by decide)
    subst M
    exact FormalOptimum.pair_count
  · rw [if_neg two]
    exact FormalOptimum.optimal_count (by omega) eq

/-- Exact count at every admissible order below the cube for n ≥ 6.
The second term is the extra orbit for even n at deficit two. -/
theorem admissible_count (hn : 6 ≤ n) (pos : 0 < M)
    (eq : M + 2^j = 2^n) (small : 2^j ≤ n) :
    Nat.card {A : Finset (ZMod M) // A.card = n ∧ Valid A} =
      (if j = 0 then M*M.totient/n else M*M.totient) +
      (if j = 1 ∧ Even n then M*M.totient/(n-1) else 0) :=
  FormalOptimum.count_exact hn pos eq small

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem eleven_count :
    Nat.card {A : Finset (ZMod 2040) // A.card = 11 ∧ Valid A} = 1044480 := by
  rw [optimal_count (n:=11) (M:=2040) (by decide) (by decide)]
  decide +kernel

#print axioms spectrum
#print axioms optimal_sets
#print axioms optimal_count
#print axioms admissible_count
#print axioms eleven_count

end Fonollosa
