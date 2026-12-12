import FormalRows.CellC

/-!
Weighted crossing estimates. The rows indexed by C have weight two.
Stripping a common sign still multiplies the weighted total by one half.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*} [DecidableEq ι]
variable {A X Y : Finset (ZMod N)} {s t C : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N}

def coeff (C : Finset ι) (i : ι) : ℚ := if i ∈ C then 2 else 1

def weighted (s C : Finset ι) (P Q : ι → Finset (ZMod N)) : ℚ :=
  ∑ i ∈ s, coeff C i * mass (P i).card (Q i).card

theorem weighted_bound [NeZero N] (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (cross : Crossing s P Q) {c : ℚ} (nonneg : 0 ≤ c)
    (bound : ∀ i ∈ s, coeff C i * ratio (P i).card (Q i).card ≤ c) :
    weighted s C P Q ≤ c := by
  calc
    _ ≤ ∑ i ∈ s, c * cost (P i).card (Q i).card := by
      apply sum_le_sum
      intro i hi
      rw [← ratio_mul_cost,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (bound i hi) (cost_pos _ _).le
    _ ≤ c := by rw [← mul_sum]; exact mul_le_of_le_one_right nonneg (bollobas hd cross)

theorem weighted_strip (C : Finset ι) (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    weighted s C P Q =
      mass X.card Y.card * weighted s C (fun i => P i \ X) (fun i => Q i \ Y) := by
  unfold weighted
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_left_comm,← mass_remove,card_sdiff_of_subset (hx i hi),card_sdiff_of_subset (hy i hi),
    Nat.sub_add_cancel (card_le_card (hx i hi)), Nat.sub_add_cancel (card_le_card (hy i hi))]

theorem weighted_one [NeZero N] (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (cross : Crossing s P Q) (positive : ∀ i ∈ s, i ∈ C → 1 ≤ (P i).card + (Q i).card) :
    weighted s C P Q ≤ 1 := by
  apply weighted_bound hd cross (by norm_num)
  intro i hi
  rw [coeff]
  by_cases ci : i ∈ C
  · rw [if_pos ci]
    linarith [ratio_one (positive i hi ci)]
  rw [if_neg ci,one_mul]
  exact ratio_from (k:=0) (by norm_num) (by norm_num) (Nat.zero_le _)

structure Mixed (A : Finset (ZMod N)) (s C : Finset ι) (P Q : ι → Finset (ZMod N))
    (z z' : ZMod N) : Prop extends Rows A s P Q where
  board : Board A
  cross : Crossing s P Q
  small : ∀ i ∈ s, i ∈ C →
    1 ≤ (P i).card ∧ (Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z
  other : ∀ i ∈ s, i ∉ C →
    ((Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z') ∨ (Q i).card = (P i).card + 2

omit [DecidableEq ι] in
theorem Mixed.mono (h : Mixed A s C P Q z z') (sub : t ⊆ s) : Mixed A t C P Q z z' :=
  ⟨h.toRows.mono sub,h.board,h.cross.mono sub,fun i hi => h.small i (sub hi),
    fun i hi => h.other i (sub hi)⟩

theorem Mixed.gain (h : Mixed A s C P Q z z') (i : ι) (hi : i ∈ s) :
    (P i).card + 1 ≤ (Q i).card := by
  by_cases ci : i ∈ C
  · exact (h.small i hi ci).2.1.ge
  rcases h.other i hi ci with ⟨e,_⟩ | e <;> omega

omit [DecidableEq ι] in
theorem Mixed.strip_one (h : Mixed A s C P Q z z') (hx : ∀ i ∈ s, X ⊆ P i)
    (hy : ∀ i ∈ s, Y ⊆ Q i) (a : X.card = 1) (b : Y.card = 1)
    (large : ∀ i ∈ s, i ∈ C → 2 ≤ (P i).card) :
    Mixed A s C (fun i => P i \ X) (fun i => Q i \ Y) (z - disp X Y) (z' - disp X Y) := by
  refine ⟨h.toRows.pin hx hy,h.board,h.cross.pin h.disj hx hy,?_,?_⟩
  · intro i hi ci
    obtain ⟨_,g,d⟩ := h.small i hi ci
    rw [card_sdiff_of_subset (hx i hi),card_sdiff_of_subset (hy i hi),a,b,
      disp_strip (hx i hi) (hy i hi),d]
    have := large i hi ci
    exact ⟨by omega,by omega,rfl⟩
  · intro i hi ci
    rw [card_sdiff_of_subset (hx i hi),card_sdiff_of_subset (hy i hi),a,b,
      disp_strip (hx i hi) (hy i hi)]
    have := card_le_card (hx i hi)
    rcases h.other i hi ci with ⟨g,d⟩ | g
    · exact Or.inl ⟨by omega,by rw [d]⟩
    · exact Or.inr (by omega)

theorem Mixed.pinned [NeZero N] (h : Mixed A s C P Q z z')
    (pin : ∃ a, ∀ i ∈ s, a ∈ Q i)
    (positive : ∀ i ∈ s, (Q i).card = (P i).card + 1 → 1 ≤ (P i).card) :
    weighted s C P Q ≤ 1/2 := by
  obtain ⟨x,p⟩ := pin
  have hx (i : ι) (_ : i ∈ s) : (∅ : Finset _) ⊆ P i := empty_subset _
  have hy (i : ι) (hi : i ∈ s) : ({x} : Finset _) ⊆ Q i := singleton_subset_iff.mpr (p i hi)
  have bound := weighted_one (C:=C) (h.toRows.pin hx hy).disj (h.cross.pin h.disj hx hy) (by
    intro i hi ci
    rw [sdiff_empty]
    exact (positive i hi (h.small i hi ci).2.1).trans (Nat.le_add_right _ _))
  rw [weighted_strip C hx hy,card_empty,card_singleton,
    show mass 0 1 = 1/2 by norm_num [mass]]
  linarith

end
end Research.Modulus.SignedRows
