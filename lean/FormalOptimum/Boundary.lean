import FormalOptimum.TallyCases
import FormalOptimum.AllCounts
import FormalOptimum.PairCover

/-! The exact counting and pair results across all boundary cases. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

def exceptionalSmall (n j : ℕ) : Prop := n = 4 ∧ j = 0 ∨ n = 5 ∧ j = 1

def predicted (n M j : ℕ) : ℕ :=
  if n = 2 then M*(M-1)/2 else
    (if j = 0 then M*M.totient/n else M*M.totient) +
    (if j = 1 ∧ Even n then M*M.totient/(n-1) else 0) +
    (if n = 4 ∧ j = 0 then M*M.totient else
      if n = 5 ∧ j = 1 then 4*(M*M.totient) else 0)

def allPairs (n M : ℕ) : Prop :=
  ∀ x y : ZMod M, ∃ A : Finset (ZMod M), A.card = n ∧ Valid A ∧ x ∈ A ∧ y ∈ A

private lemma boundary_of_tally [NeZero M] {c : ℕ} (hn : 0 < n) (pass : tally n M c = true)
    (value : c*M = predicted n M j * n) :
    count n M = predicted n M j ∧ allPairs n M :=
  ⟨Nat.eq_of_mul_eq_mul_right hn ((tally_count pass).trans value),tally_pairs pass⟩

set_option maxHeartbeats 0
set_option maxRecDepth 200000

lemma boundary_cases (lo : 2 ≤ n) (hi : n ≤ 5) (eq : M + 2^j = 2^n)
    (small : 2^j ≤ n) :
      (n = 2 ∧ M = 2 ∧ j = 1) ∨
      (n = 2 ∧ M = 3 ∧ j = 0) ∨
      (n = 3 ∧ M = 6 ∧ j = 1) ∨
      (n = 3 ∧ M = 7 ∧ j = 0) ∨
      (n = 4 ∧ M = 12 ∧ j = 2) ∨
      (n = 4 ∧ M = 14 ∧ j = 1) ∨
      (n = 4 ∧ M = 15 ∧ j = 0) ∨
      (n = 5 ∧ M = 28 ∧ j = 2) ∨
      (n = 5 ∧ M = 30 ∧ j = 1) ∨
      (n = 5 ∧ M = 31 ∧ j = 0) := by
  have lj : j ≤ 2 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ j by omega)
    omega
  have value : M = 2^n-2^j := by omega
  rw [value]
  interval_cases n <;> interval_cases j <;> first | decide | norm_num at small

lemma boundary (lo : 2 ≤ n) (hi : n ≤ 5) (eq : M + 2^j = 2^n) (small : 2^j ≤ n) :
    count n M = predicted n M j ∧ allPairs n M ∧
      (exceptionalSmall n j ∨ 2^(n-j)-1 = 1 ∨ Nat.Prime (2^(n-j)-1)) := by
  have cases := boundary_cases lo hi eq small
  rw [← and_assoc]
  rcases cases with ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · exact ⟨boundary_of_tally (by decide) tally_2 (by decide +kernel), by
      unfold exceptionalSmall
      decide +kernel⟩
  · exact ⟨boundary_of_tally (by decide) tally_3 (by decide +kernel), by
      unfold exceptionalSmall
      decide +kernel⟩
  · exact ⟨boundary_of_tally (by decide) tally_6 (by decide +kernel), by
      unfold exceptionalSmall
      decide +kernel⟩
  · exact ⟨boundary_of_tally (by decide) tally_7 (by decide +kernel), by
      unfold exceptionalSmall
      decide +kernel⟩
  · exact ⟨boundary_of_tally (by decide) tally_12 (by decide +kernel), by
      unfold exceptionalSmall
      decide +kernel⟩
  · exact ⟨boundary_of_tally (by decide) tally_14 (by decide +kernel), by
      unfold exceptionalSmall
      decide +kernel⟩
  · exact ⟨boundary_of_tally (by decide) tally_15 (by decide +kernel), by
      unfold exceptionalSmall
      decide +kernel⟩
  · exact ⟨boundary_of_tally (by decide) tally_28 (by decide +kernel), by
      unfold exceptionalSmall
      decide +kernel⟩
  · exact ⟨boundary_of_tally (by decide) tally_30 (by decide +kernel), by
      unfold exceptionalSmall
      decide +kernel⟩
  · exact ⟨boundary_of_tally (by decide) tally_31 (by decide +kernel), by
      unfold exceptionalSmall
      decide +kernel⟩

theorem count_uniform (hn : 2 ≤ n) (pos : 0 < M) (eq : M + 2^j = 2^n)
    (small : 2^j ≤ n) : count n M = predicted n M j := by
  by_cases sm : n ≤ 5
  · exact (boundary hn sm eq small).1
  rw [count_exact (by omega) pos eq small,predicted,if_neg (by omega : n ≠ 2),
    if_neg (by omega : ¬ (n = 4 ∧ j = 0)),if_neg (by omega : ¬ (n = 5 ∧ j = 1)),add_zero]

theorem pair_uniform (hn : 2 ≤ n) (pos : 0 < M) (eq : M+2^j = 2^n) (small : 2^j ≤ n)
    {x y : ZMod M} (ne : x ≠ y) :
    (∃ A : Finset (ZMod M), A.card = n ∧ Valid A ∧ x ∈ A ∧ y ∈ A) ↔
      exceptionalSmall n j ∨ allowed j (n-j) x y := by
  by_cases sm : n ≤ 5
  · obtain ⟨_,pairs,test⟩ := boundary hn sm eq small
    refine iff_of_true (pairs x y) ?_
    have hj := deficit_lt small
    exact test.imp_right (allowed_of_prime x y (by omega) (pair_modulus eq hj))
  · have no : ¬ exceptionalSmall n j := by unfold exceptionalSmall; omega
    rw [or_iff_right no]
    exact pair_criterion hn pos eq small (Or.inl (by omega)) ne

theorem cover_uniform (hn : 2 ≤ n) (pos : 0 < M) (eq : M+2^j = 2^n) (small : 2^j ≤ n) :
    (∀ x y : ZMod M, x ≠ y →
      ∃ A : Finset (ZMod M), A.card = n ∧ Valid A ∧ x ∈ A ∧ y ∈ A) ↔
      exceptionalSmall n j ∨ 2^(n-j)-1 = 1 ∨ Nat.Prime (2^(n-j)-1) := by
  by_cases sm : n ≤ 5
  · obtain ⟨_,pairs,test⟩ := boundary hn sm eq small
    exact iff_of_true (fun x y _ => pairs x y) test
  · have no : ¬ exceptionalSmall n j := by unfold exceptionalSmall; omega
    rw [or_iff_right no]
    exact pair_cover hn pos eq small (Or.inl (by omega))

end
#print axioms count_uniform
#print axioms pair_uniform
#print axioms cover_uniform
end FormalOptimum
