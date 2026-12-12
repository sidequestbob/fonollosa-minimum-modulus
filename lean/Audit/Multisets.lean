import Fonollosa

/- A formulation using Mathlib multisets, with neither a logarithm nor truncated
subtraction in the final statement. This file only consumes the claimed theorem. -/
namespace Referee

theorem multiset_iff {M : ℕ} (A : Finset (ZMod M)) :
    Research.Modulus.Valid A ↔
      ∀ t : Multiset (ZMod M), (∀ a ∈ t, a ∈ A) → t.card = A.card →
        t.sum = A.val.sum → t = A.val := by
  constructor
  · intro valid t sub size total
    have ss : t.toFinset ⊆ A := fun _ h => sub _ (Multiset.mem_toFinset.mp h)
    rw [Finset.sum_multiset_count_of_subset t A ss, Finset.sum_val] at total
    have h := valid (fun a => t.count a) ((Multiset.sum_count_eq_card sub).trans size) total
    apply Multiset.ext.mpr
    intro a
    by_cases ha : a ∈ A
    · exact (h a ha).trans (Multiset.count_eq_one_of_mem A.nodup ha).symm
    · exact (Multiset.count_eq_zero.mpr (fun hm => ha (sub a hm))).trans
        (Multiset.count_eq_zero.mpr ha).symm
  · intro only w size total a ha
    let t : Multiset (ZMod M) := ∑ b ∈ A, w b • ({b} : Multiset (ZMod M))
    have times (b : ZMod M) : t.count b = if b ∈ A then w b else 0 := by
      simp [t, Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton,
        Finset.sum_ite_eq]
    have sub : ∀ b ∈ t, b ∈ A := by
      intro b hb
      by_contra miss
      exact Multiset.count_eq_zero.mp (by rw [times, if_neg miss]) hb
    have ss : t.toFinset ⊆ A := fun _ h => sub _ (Multiset.mem_toFinset.mp h)
    have same : t = A.val := by
      apply only t sub
      · rw [← Multiset.sum_count_eq_card sub, ← size]
        exact Finset.sum_congr rfl fun b hb => (times b).trans (if_pos hb)
      · rw [Finset.sum_multiset_count_of_subset t A ss, Finset.sum_val]
        refine Eq.trans ?_ total
        exact Finset.sum_congr rfl fun b hb => by rw [times, if_pos hb]
    have := (times a).trans (if_pos ha)
    rw [same] at this
    exact this.symm.trans (Multiset.count_eq_one_of_mem A.nodup ha)

theorem exact_minimum (n k : ℕ) (hn : 2 ≤ n) (lo : 2^k ≤ n) (hi : n < 2^(k+1)) :
    ∃ L : ℕ, 0 < L ∧ L + 2^k = 2^n ∧
      (∃ A : Finset (ZMod L), A.card = n ∧
        ∀ t : Multiset (ZMod L), (∀ a ∈ t, a ∈ A) → t.card = n →
          t.sum = A.val.sum → t = A.val) ∧
      (∀ M : ℕ, 0 < M → ∀ A : Finset (ZMod M), A.card = n →
        (∀ t : Multiset (ZMod M), (∀ a ∈ t, a ∈ A) → t.card = n →
          t.sum = A.val.sum → t = A.val) → L ≤ M) := by
  have h := Fonollosa.least_modulus n hn
  rw [Nat.log_eq_of_pow_le_of_lt_pow lo hi] at h
  obtain ⟨pos, A, ha, ok⟩ := h.1
  have ub := Nat.lt_pow_self (by decide : 1 < 2) (n := n)
  refine ⟨_, pos, Nat.sub_add_cancel (lo.trans ub.le), ⟨A, ha, ?_⟩, ?_⟩
  · intro t sub size total
    exact (multiset_iff A).mp ok t sub (size.trans ha.symm) total
  · intro M hm B hb only
    exact h.2 ⟨hm, B, hb, (multiset_iff B).mpr fun t sub size =>
      only t sub (size.trans hb)⟩

#print axioms multiset_iff
#print axioms exact_minimum
end Referee
