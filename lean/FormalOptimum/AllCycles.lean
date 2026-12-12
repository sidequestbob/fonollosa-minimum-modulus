import FormalOptimum.FindSmall
import FormalOptimum.Boundary

/-! Below the binary cube a valid set has a unique nontrivial centered cycle, except at order two. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

open Orbit Deletion
variable {C D S T : Finset (ZMod M)} {g x y z : ZMod M}


private lemma small_exists (hn : 2 ≤ n) (le : n ≤ 5) (lt : 2 < M)
    (eq : M+2^j = 2^n) (small : 2^j ≤ n) (ne : M ≠ threshold n)
    (size : A.card = n) (ok : Valid A) : ∃ c C, Centered A c C := by
  rcases boundary_cases hn le eq small with ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · omega
  · exact find_center ok size hn (by decide) returned_3
  · exact (ne (by decide)).elim
  · exact find_center ok size hn (by decide) returned_7
  · exact (ne (by decide)).elim
  · exact find_center ok size hn (by decide) returned_14
  · exact find_center ok size hn (by decide) returned_15
  · exact (ne (by decide)).elim
  · exact find_center ok size hn (by decide) returned_30
  · exact find_center ok size hn (by decide) returned_31

private lemma small_divisor {r k : ℕ} (low : 0 < r) (up : r ≤ 5)
    (div : k ∣ r) (big : 2 ≤ k) : k = r ∨ (k = 2 ∧ r = 4) := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd low div) with eq | less
  · exact Or.inl eq
  have two : 2*k ≤ r := by
    obtain ⟨d,e⟩ := div
    have dd : 2 ≤ d := by
      by_contra! h
      interval_cases d <;> simp at e <;> omega
    rw [e,mul_comm 2]
    exact Nat.mul_le_mul_left _ dd
  have eq : k = 2 := by omega
  rw [eq] at div
  omega

lemma small_unique [NeZero M] (h : Centered A u C) (p : Centered A v D)
    {r : ℕ} (form : M = 2^j*(2^r-1)) (low : 0 < r) (up : r ≤ 5) :
    u = v ∧ C = D := by
  apply (same_or_coprime h p).resolve_right
  intro cop
  have dv := cop.mul_dvd_of_dvd_of_dvd (h.divides form) (p.divides form)
  have size := Nat.le_of_dvd low dv
  have cl := h.large
  have dl := p.large
  have two : C.card = 2 ∧ D.card = 2 := by constructor <;> nlinarith
  rw [two.1,two.2] at cop
  exact absurd cop (by decide)

theorem cycle_uniform (hn : 2 ≤ n) (lt : 2 < M) (eq : M+2^j = 2^n)
    (small : 2^j ≤ n) (size : A.card = n) (hv : Valid A) :
    ∃ c C, Centered A c C ∧
      (C.card = n-j ∨ (C.card = 2 ∧ exceptionalSmall n j)) ∧
      ∀ v D, Centered A v D → v = c ∧ D = C := by
  have pos : 0 < M := by omega
  let _ : NeZero M := ⟨pos.ne'⟩
  by_cases scope : 6 ≤ n ∨ M = threshold n
  · have bigger : 3 ≤ n := by
      by_contra! h
      have two : n = 2 := by omega
      obtain e := scope.resolve_left (by omega)
      have val : threshold n = 2 := by rw [two]; decide
      omega
    obtain ⟨c,C,cycle,card,unique⟩ := one_center bigger pos eq small scope size hv
    exact ⟨c,C,cycle,Or.inl card,unique⟩
  push Not at scope
  obtain ⟨c,C,cycle⟩ := small_exists hn (by omega) lt eq small scope.2 size hv
  have hj := deficit_lt small
  have form := pair_modulus eq hj
  refine ⟨c,C,cycle,?_,fun v D hp => small_unique hp cycle form (by omega) (by omega)⟩
  rcases small_divisor (by omega : 0 < n-j) (by omega) (cycle.divides form) cycle.large
    with card | ⟨two,four⟩
  · exact Or.inl card
  · exact Or.inr ⟨two,by unfold exceptionalSmall; omega⟩

end
#print axioms cycle_uniform
end FormalOptimum
