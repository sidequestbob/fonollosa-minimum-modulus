import FormalRows.WeightedLarge
import FormalRows.WeightedSmall

/-!
The weighted high-family estimates from the end of the center argument.
Within the proof the rows of weight two are called marked rows.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
variable {A : Finset (ZMod N)} {s t C : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N} {i : ι}

theorem Mixed.one_small (h : Mixed A s C P Q z z')
    (hi : i ∈ s) (ci : i ∈ C) (one : (P i).card = 1)
    (large : ∀ j ∈ s, j ∈ C → j ≠ i → 2 ≤ (P j).card) : weighted s C P Q ≤ 9/16 := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨u,v,_,pair⟩ := card_eq_two.mp (show (Q i).card = 2 by rw [(h.small i hi ci).2.1,one])
  let L := (s.erase i).filter (fun k => u ∈ P k)
  let R := (s.erase i).filter (fun k => u ∉ P k)
  have part (t : Finset ι) (sub : t ⊆ s.erase i) (a : ZMod N) (fix : ∀ k ∈ t, a ∈ P k) :
      weighted t C P Q ≤ 5/32 := by
    have incl := sub.trans (erase_subset i s)
    have pin (k : ι) (hk : k ∈ t) : ({a} : Finset _) ⊆ P k := singleton_subset_iff.mpr (fix k hk)
    have neg (k : ι) (hk : k ∈ t) : ({x} : Finset _) ⊆ Q k :=
      singleton_subset_iff.mpr (h.cross.symm.singleton (incl hk) hi (mem_erase.mp (sub hk)).1 hx)
    have residual := (h.mono incl).strip_one pin neg (card_singleton _) (card_singleton _)
      (fun k hk ck => large k (incl hk) ck (mem_erase.mp (sub hk)).1)
    rw [weighted_strip C pin neg,card_singleton,card_singleton,
      show mass 1 1 = 1/4 by norm_num [mass]]
    linarith only [residual.coarse]
  have left := part L (filter_subset _ _) u (fun _ hk => (mem_filter.mp hk).2)
  have right := part R (filter_subset _ _) v (by
    intro k hk
    obtain ⟨mem,notu⟩ := mem_filter.mp hk
    obtain ⟨ne,sk⟩ := mem_erase.mp mem
    obtain ⟨y,yk,yi⟩ := h.cross k sk i hi ne
    rw [pair,mem_insert,mem_singleton] at yi
    rcases yi with rfl | rfl
    · exact False.elim (notu yk)
    · exact yk)
  have split : weighted s C P Q = 1/4 + (weighted L C P Q + weighted R C P Q) := by
    unfold weighted L R
    rw [sum_filter_add_sum_filter_not,← add_sum_erase s _ hi,(h.small i hi ci).2.1,one]
    norm_num [coeff,ci,mass]
  linarith only [split,left,right]

theorem Mixed.none_small (h : Mixed A s C P Q z z')
    (large : ∀ i ∈ s, i ∈ C → 2 ≤ (P i).card) : weighted s C P Q ≤ 135/232 := by
  by_cases big : ∀ i ∈ s, 2 ≤ (P i).card
  · exact h.large big
  push Not at big
  obtain ⟨i,hi,tiny⟩ := big
  have ci : i ∉ C := fun c => (not_le.mpr tiny) (large i hi c)
  rcases show (P i).card = 0 ∨ (P i).card = 1 by omega with zero | one
  · have eq := h.cross.alone hi (card_eq_zero.mp zero)
    unfold weighted
    rw [eq,sum_singleton,coeff,if_neg ci]
    rcases h.other i hi ci with ⟨g,_⟩ | g <;> norm_num [mass,g,zero]
  · have rest := h.after_one hi one (fun j hj cj _ => large j hj cj)
    have size : mass (P i).card (Q i).card ≤ 1/8 := by
      rcases h.other i hi ci with ⟨g,_⟩ | g <;> norm_num [mass,g,one]
    have split : weighted s C P Q = mass (P i).card (Q i).card + weighted (s.erase i) C P Q := by
      unfold weighted
      rw [← add_sum_erase s _ hi,coeff,if_neg ci,one_mul]
    linarith only [rest,size,split]

theorem Mixed.high (h : Mixed A s C P Q z z') : weighted s C P Q ≤ 135/232 := by
  by_cases large : ∀ i ∈ s, i ∈ C → 2 ≤ (P i).card
  · exact h.none_small large
  push Not at large
  obtain ⟨i,hi,ci,sm⟩ := large
  have one : (P i).card = 1 := by have := (h.small i hi ci).1; omega
  by_cases rest : ∀ j ∈ s, j ∈ C → j ≠ i → 2 ≤ (P j).card
  · exact (h.one_small hi ci one rest).trans (by norm_num)
  push Not at rest
  obtain ⟨j,hj,cj,ne,low⟩ := rest
  have two : (P j).card = 1 := by have := (h.small j hj cj).1; omega
  exact (h.two_small hi ci one hj cj two ne.symm).trans (by norm_num)

theorem weighted_high (h : Rows A s P Q) (board : Board A) (cross : Crossing s P Q)
    (small : ∀ i ∈ s, i ∈ C →
      1 ≤ (P i).card ∧ (Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z)
    (other : ∀ i ∈ s, i ∉ C →
      ((Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z') ∨ (Q i).card = (P i).card + 2) :
    (∑ i ∈ s, (if i ∈ C then 2 else 1) * mass (P i).card (Q i).card) ≤ 135/232 :=
  (show Mixed A s C P Q z z' from ⟨h,board,cross,small,other⟩).high

theorem weighted_pinned (h : Rows A s P Q) (board : Board A) (cross : Crossing s P Q)
    (small : ∀ i ∈ s, i ∈ C →
      1 ≤ (P i).card ∧ (Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z)
    (other : ∀ i ∈ s, i ∉ C →
      ((Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z') ∨ (Q i).card = (P i).card + 2)
    (pin : ∃ a, ∀ i ∈ s, a ∈ Q i)
    (positive : ∀ i ∈ s, (Q i).card = (P i).card + 1 → 1 ≤ (P i).card) :
    (∑ i ∈ s, (if i ∈ C then 2 else 1) * mass (P i).card (Q i).card) ≤ 1/2 :=
  (show Mixed A s C P Q z z' from ⟨h,board,cross,small,other⟩).pinned pin positive

end
end Research.Modulus.SignedRows
