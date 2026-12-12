import FormalOptimum.PairCover

/-!
# Extending a prescribed pair

An exact difference test for every optimal order, and all admissible
orders below the cube once n is at least six. It requires no primality
assumption and includes the case of antipodes.
-/

namespace Fonollosa
open Finset Research.Modulus
variable {M n j : ℕ}

/-- The odd part of the gcd must be a Mersenne number indexed by a
divisor of n−j. This condition is also sufficient. -/
theorem prescribed_pair (hn : 2 ≤ n) (pos : 0 < M) (eq : M + 2^j = 2^n)
    (small : 2^j ≤ n) (scope : 6 ≤ n ∨ M = 2^n - 2^(Nat.log 2 n))
    {x y : ZMod M} (ne : x ≠ y) :
    (∃ A : Finset (ZMod M), A.card = n ∧ Valid A ∧ x ∈ A ∧ y ∈ A) ↔
      ∃ t s : ℕ, t ≤ j ∧ s ∣ n-j ∧ 0 < s ∧ M.gcd (x-y).val = 2^t*(2^s-1) :=
  FormalOptimum.pair_criterion hn pos eq small scope ne

/-- All distinct pairs can be prescribed exactly when the odd part of
the modulus is 1 or a prime. -/
theorem every_pair (hn : 2 ≤ n) (pos : 0 < M) (eq : M + 2^j = 2^n)
    (small : 2^j ≤ n) (scope : 6 ≤ n ∨ M = 2^n - 2^(Nat.log 2 n)) :
    (∀ x y : ZMod M, x ≠ y →
      ∃ A : Finset (ZMod M), A.card = n ∧ Valid A ∧ x ∈ A ∧ y ∈ A) ↔
      2^(n-j)-1 = 1 ∨ Nat.Prime (2^(n-j)-1) :=
  FormalOptimum.pair_cover hn pos eq small scope

/-- The order at the minimum is forced, so the pair criterion needs
only a size condition there. -/
theorem optimal_pair (hn : 2 ≤ n) (opt : M = 2^n - 2^(Nat.log 2 n))
    {x y : ZMod M} (ne : x ≠ y) :
    (∃ A : Finset (ZMod M), A.card = n ∧ Valid A ∧ x ∈ A ∧ y ∈ A) ↔
      ∃ t s : ℕ, t ≤ Nat.log 2 n ∧ s ∣ n - Nat.log 2 n ∧ 0 < s ∧
        M.gcd (x-y).val = 2^t*(2^s-1) := by
  obtain ⟨pos,_,eq,small⟩ := FormalOptimum.threshold_data hn opt
  exact prescribed_pair hn pos eq small (Or.inr opt) ne

#print axioms prescribed_pair
#print axioms every_pair
#print axioms optimal_pair
end Fonollosa
