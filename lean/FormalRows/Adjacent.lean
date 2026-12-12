import FormalRows.High

/-!
Two assignments on a five-label core differing at one position. If the
smaller positive set carries a residual singleton, every compatible row
at the other assignment has the opposite exterior sign.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

section
variable {α : Type*} [DecidableEq α] {T U C : Finset α}

structure Adjacent (C T U : Finset α) : Prop where
  step : T ⊆ U
  sub : U ⊆ C
  size : U.card = T.card + 1

omit [DecidableEq α] in
theorem Adjacent.lower (a : Adjacent C T U) : T ⊆ C := a.step.trans a.sub

theorem Adjacent.rev (a : Adjacent C T U) : Adjacent C (C \ U) (C \ T) where
  step := sdiff_subset_sdiff (Subset.refl _) a.step
  sub := sdiff_subset
  size := by
    have := card_le_card a.sub
    rw [card_sdiff_of_subset a.lower,card_sdiff_of_subset a.sub]
    have := a.size
    omega

theorem Adjacent.flip (a : Adjacent C T U) :
    ∃ x ∈ C, x ∉ T ∧ x ∈ U ∧ U = insert x T ∧ C \ T = insert x (C \ U) := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (U \ T).card = 1 by
    rw [card_sdiff_of_subset a.step,a.size]; omega)
  have both := mem_sdiff.mp (show x ∈ U \ T by simp [hx])
  have u : U = insert x T := by rw [← singleton_union,← hx,sdiff_union_of_subset a.step]
  refine ⟨x,a.sub both.1,both.2,both.1,u,?_⟩
  have xc := a.sub both.1
  ext y
  simp only [u,mem_insert,mem_sdiff]
  grind only

end

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j : ι}

theorem High.one_full (h : High A s P Q z) (size : C.card = 5)
    (sub : T ⊆ C) (hi : i ∈ chosen s P Q C T)
    (one : (trim C P i).card + (trim C Q i).card ≤ 1) :
    P i ∩ C = T ∧ Q i ∩ C = C \ T := by
  apply h.fill sub hi
  have := h.big i (chosen_subset hi)
  have := h.bal i (chosen_subset hi)
  omega

theorem High.exterior (h : High A s P Q z) (size : C.card = 5) (a : Adjacent C T U)
    (hi : i ∈ chosen s P Q C T) (one : (trim C P i).card + (trim C Q i).card ≤ 1)
    (hj : j ∈ chosen s P Q C U) :
    trim C P i ⊆ trim C Q j ∧ (trim C P i).card = 1 ∧
      2 ≤ (trim C P j).card + (trim C Q j).card := by
  obtain ⟨x,xc,xt,xu,e1,e2⟩ := a.flip
  obtain ⟨pi,qi⟩ := h.one_full size a.lower hi one
  have xq : x ∈ Q i := (mem_inter.mp (show x ∈ Q i ∩ C by rw [qi]; exact mem_sdiff.mpr ⟨xc,xt⟩)).1
  have ne : i ≠ j := by
    rintro rfl
    exact disjoint_left.mp (mem_chosen.mp hj).2.2 xq xu
  obtain ⟨y,yi,yj⟩ := h.cross.comparable a.step hi hj ne
  have pos := card_pos.mpr (show (trim C P i).Nonempty from ⟨_,yi⟩)
  have p := show (trim C P i).card = 1 by omega
  have sub := h.cross.compare_one a.step hi hj ne p
  refine ⟨sub,p,?_⟩
  by_contra! no
  obtain ⟨pj,qj⟩ := h.one_full size a.sub hj (by omega)
  have pos' := card_pos.mpr (show (trim C Q j).Nonempty from ⟨_,yj⟩)
  have iy : trim C P i = {y} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr yi) (by rw [p,card_singleton])).symm
  have jy : trim C Q j = {y} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr yj) (by rw [card_singleton]; omega)).symm
  have eqi := h.residual C (chosen_subset hi)
  have eqj := h.residual C (chosen_subset hj)
  rw [pi,qi,e2,iy,card_eq_zero.mp (show (trim C Q i).card = 0 by omega)] at eqi
  rw [pj,e1,qj,jy,card_eq_zero.mp (show (trim C P j).card = 0 by omega)] at eqj
  have xu' : x ∉ C \ U := fun k => (mem_sdiff.mp k).2 xu
  simp only [disp,val_sum_id,sum_singleton,sum_empty,sum_insert xt,sum_insert xu'] at eqi eqj
  have xy : x ≠ y := by
    rintro rfl
    exact (mem_sdiff.mp yi).2 xc
  exact xy (h.board.double _ (h.neg i (chosen_subset hi) xq)
    _ (h.pos i (chosen_subset hi) (mem_sdiff.mp yi).1) (by linear_combination -eqi + eqj))

theorem High.singleton_neighbor [NeZero N] (h : High A s P Q z)
    (size : C.card = 5) (a : Adjacent C T U)
    (hi : i ∈ chosen s P Q C T) (one : (trim C P i).card + (trim C Q i).card ≤ 1) :
    localMass s P Q C U ≤ 1/4 := by
  by_cases empty : chosen s P Q C U = ∅
  · simp [localMass,empty,total]
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr empty
  have p := (h.exterior size a hi one hj).2.1
  have sub (k : ι) (hk : k ∈ chosen s P Q C U) := (h.exterior size a hi one hk).1
  have rows := h.rows C U
  have cross := (h.cross.chosen C U).symm.pin_pos (fun k hk => (rows.disj k hk).symm) sub
  have b := cross.support_one (fun k hk => (rows.disj k hk).symm.mono_left sdiff_subset) (by
    intro k hk
    have := (h.exterior size a hi one hk).2.2
    rw [card_sdiff_of_subset (sub k hk),p]
    omega)
  rw [localMass,← total_symm]
  unfold total at *
  rw [sum_mass_strip sub (Y:=∅) (fun _ _ => empty_subset _),p]
  simp only [card_empty,sdiff_empty]
  rw [show mass 1 0 = 1/2 by norm_num [mass]]
  linarith

end
end Research.Modulus.SignedRows
