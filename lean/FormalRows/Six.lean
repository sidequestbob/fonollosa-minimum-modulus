import FormalRows.High

/-!
The six-label estimate. A conditional mass above 1/2 identifies a whole
internal row. It forbids every two-element subassignment, and two such
rows cannot forbid the same pair.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U D : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j : ι}

theorem High.internal [NeZero N] (h : High A s P Q z) (size : C.card = 6)
    (sub : T ⊆ C) (heavy : 1/2 < localMass s P Q C T) :
    T.card = 3 ∧ ∃ i ∈ s, P i = T ∧ Q i = C \ T := by
  have small : ∃ i ∈ chosen s P Q C T, (trim C P i).card + (trim C Q i).card < 1 := by
    by_contra! no
    exact (not_le.mpr heavy) ((h.cross.chosen C T).support_one (h.rows C T).disj no)
  obtain ⟨i,hi,tiny⟩ := small
  have si := chosen_subset hi
  have := h.big i si
  have := h.bal i si
  have := (mem_chosen.mp hi).2.size sub
  have := trim_card C P i
  have := trim_card C Q i
  obtain ⟨p,q⟩ := h.fill sub hi (by omega)
  have pi : P i = T := (eq_of_subset_of_card_le inter_subset_left
    (show (P i).card ≤ (P i ∩ C).card by omega)).symm.trans p
  have qi : Q i = C \ T := (eq_of_subset_of_card_le inter_subset_left
    (show (Q i).card ≤ (Q i ∩ C).card by omega)).symm.trans q
  exact ⟨by rw [← pi]; omega,i,si,pi,qi⟩

theorem High.forbidden [NeZero N] (h : High A s P Q z) (size : C.card = 6)
    (sub : T ⊆ C) (heavy : 1/2 < localMass s P Q C T)
    (small : D.card = 2) (below : D ⊆ T) : localMass s P Q C D = 0 := by
  obtain ⟨three,i,hi,pi,qi⟩ := h.internal size sub heavy
  apply localMass_zero
  intro j hj agree
  by_cases ne : j = i
  · subst j
    have := card_le_card agree.1
    rw [pi,inter_eq_left.mpr sub] at this
    omega
  obtain ⟨x,hx,hy⟩ := h.cross j hj i hi ne
  rw [qi] at hy
  exact (mem_sdiff.mp hy).2 (below (agree.1 (mem_inter.mpr ⟨hx,(mem_sdiff.mp hy).1⟩)))

theorem disp_full (sub : T ⊆ C) :
    disp T (C \ T) = (∑ x ∈ T, x) + (∑ x ∈ T, x) - ∑ x ∈ C, x := by
  simp only [disp,val_sum_id]
  rw [← sum_sdiff (f:=fun x => x) sub]
  abel

theorem High.unique_forbidden [NeZero N] (h : High A s P Q z) (size : C.card = 6)
    (st : T ⊆ C) (su : U ⊆ C)
    (ht : 1/2 < localMass s P Q C T) (hu : 1/2 < localMass s P Q C U)
    (small : D.card = 2) (dt : D ⊆ T) (du : D ⊆ U) : T = U := by
  obtain ⟨t,i,hi,pi,qi⟩ := h.internal size st ht
  obtain ⟨u,j,hj,pj,qj⟩ := h.internal size su hu
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (T \ D).card = 1 by rw [card_sdiff_of_subset dt,t,small])
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (U \ D).card = 1 by rw [card_sdiff_of_subset du,u,small])
  have tx : x ∈ T := (mem_sdiff.mp (show x ∈ T \ D by simp [hx])).1
  have uy : y ∈ U := (mem_sdiff.mp (show y ∈ U \ D by simp [hy])).1
  have eq := (h.shift i hi).trans (h.shift j hj).symm
  rw [pi,qi,pj,qj,disp_full st,disp_full su,← sum_sdiff (f:=fun x => x) dt,
    ← sum_sdiff (f:=fun x => x) du,hx,hy,sum_singleton,sum_singleton] at eq
  have xy := h.board.double x (h.pos i hi (by rw [pi]; exact tx))
    y (h.pos j hj (by rw [pj]; exact uy)) (by linear_combination eq)
  rw [← sdiff_union_of_subset dt,← sdiff_union_of_subset du,hx,hy,xy]

theorem sum_half_of_compensation {β : Type*} (V : Finset β) (f : β → ℚ)
    (bound : ∀ T ∈ V, f T ≤ 1) (count : (V.filter (fun T => 1/2 < f T)).card ≤
      (V.filter (fun T => f T = 0)).card) : ∑ T ∈ V, f T ≤ V.card / 2 := by
  have le : ∑ T ∈ V, f T ≤ ∑ T ∈ V, (1 + ind (1/2 < f T) - ind (f T = 0))/2 := by
    apply sum_le_sum
    intro T ht
    by_cases zero : f T = 0
    · norm_num [zero,ind]
    by_cases big : 1/2 < f T
    · rw [ind_true big,ind_false zero]
      linarith [bound T ht]
    · rw [ind_false big,ind_false zero]
      linarith
  rw [← sum_div,sum_sub_distrib,sum_add_distrib,sum_ind_eq,sum_ind_eq,sum_const,nsmul_eq_mul] at le
  have cast : ((V.filter (fun T => 1/2 < f T)).card : ℚ) ≤
      (V.filter (fun T => f T = 0)).card := by exact_mod_cast count
  linarith

theorem High.six [NeZero N] (h : High A s P Q z) (size : C.card = 6)
    {V : Finset (Finset (ZMod N))} (sub : ∀ T ∈ V, T ⊆ C)
    (pair : ∀ T ∈ V, T.card = 3 → ∃ D ∈ V, D.card = 2 ∧ D ⊆ T) :
    ∑ T ∈ V, localMass s P Q C T ≤ V.card / 2 := by
  apply sum_half_of_compensation
  · exact fun T _ => (h.cross.chosen C T).le_default (h.rows C T).disj
  let W := V.filter (fun T => 1/2 < localMass s P Q C T)
  have exists_good (T : Finset (ZMod N)) (ht : T ∈ W) :
      ∃ D ∈ V, D.card = 2 ∧ D ⊆ T := by
    obtain ⟨tv,big⟩ := mem_filter.mp ht
    exact pair T tv (h.internal size (sub T tv) big).1
  choose! g good using exists_good
  apply card_le_card_of_injOn g
  · intro T ht
    obtain ⟨tv,big⟩ := mem_filter.mp ht
    obtain ⟨dv,two,below⟩ := good T ht
    exact mem_filter.mpr ⟨dv,h.forbidden size (sub T tv) big two below⟩
  · intro T ht U hu same
    obtain ⟨tv,bt⟩ := mem_filter.mp ht
    obtain ⟨uv,bu⟩ := mem_filter.mp hu
    obtain ⟨_,two,dt⟩ := good T ht
    exact h.unique_forbidden size (sub T tv) (sub U uv) bt bu two dt
      (by rw [same]; exact (good U hu).2.2)

end
end Research.Modulus.SignedRows
