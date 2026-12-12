import FormalRows.IncidenceA

/-!
A type B row specifies three core signs. The two completions are one
edge and one balanced assignment, yielding the total B-count identity.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}

def Bpart (a b c d : ZMod N) (L R : Finset (ZMod N)) : Prop :=
  (L = {c} ∧ (R = {a,b} ∨ R = {a,d} ∨ R = {b,d})) ∨
  (L = {d} ∧ (R = {a,b} ∨ R = {a,c} ∨ R = {b,c}))

def matchValue (L R T : Finset (ZMod N)) : ℚ := ind (L ⊆ T ∧ Disjoint R T)

theorem Face.Bpart (h : Face A s P Q z n C a b c d) (hi : i ∈ s) (rank : n i = 3)
    (p : (trim C P i).card = 2) (q : (trim C Q i).card = 1) :
    SignedRows.Bpart a b c d (P i ∩ C) (Q i ∩ C) := by
  obtain ⟨x,hx,px⟩ := h.singleton_core hi p rank
  have := h.rev.split hi
  obtain ⟨y,w,yw,qy⟩ := card_eq_two.mp (show (Q i ∩ C).card = 2 by omega)
  have ys : ({y,w} : Finset _) ⊆ C := by rw [← qy]; exact inter_subset_right
  have dj : Disjoint (P i ∩ C) (Q i ∩ C) := (h.disj i hi).mono inter_subset_left inter_subset_left
  rw [px,qy] at dj ⊢
  rw [h.core] at ys
  simp only [insert_subset_iff,singleton_subset_iff,disjoint_singleton_left,mem_insert,
    mem_singleton,SignedRows.Bpart,pair_eq_or,singleton_inj] at ys dj ⊢
  grind (splits := 24) only

theorem Face.pattern_B (h : Face A s P Q z n C a b c d)
    (hi : i ∈ marksB s (trim C P) (trim C Q)) :
    SignedRows.Bpart a b c d (P i ∩ C) (Q i ∩ C) ∨
    SignedRows.Bpart c d a b (Q i ∩ C) (P i ∩ C) := by
  have si := (mem_B.mp hi).1
  have m : i ∈ bSet s P Q C (P i ∩ C) :=
    mem_bSet.mpr ⟨hi,Subset.refl _,(h.disj i si).symm.mono_right inter_subset_left⟩
  have size := (h.cell (T:=P i ∩ C) inter_subset_right).B_size m
  rcases size with ⟨rank,⟨p,q⟩|⟨p,q⟩⟩
  · exact Or.inl (h.Bpart si rank p q)
  · exact Or.inr (h.rev.Bpart si rank q p)

set_option maxHeartbeats 800000 in
theorem matchValue_flow {L R : Finset (ZMod N)} (diff : Four a b c d)
    (shape : Bpart a b c d L R ∨ Bpart c d a b R L) :
    matchValue L R {c} + matchValue L R {b,c,d} + matchValue L R {d} + matchValue L R {a,c,d} =
      matchValue L R {a,c} + matchValue L R {b,c} + matchValue L R {b,d} + matchValue L R {a,d} +
        matchValue L R {c,d} := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := diff
  have ba := ab.symm
  have ca := ac.symm
  have da := ad.symm
  have cb := bc.symm
  have db := bd.symm
  have dc := cd.symm
  unfold Bpart at shape
  rcases shape with
    (⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩) | (⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩)
  all_goals
    simp only [matchValue,ind,insert_subset_iff,singleton_subset_iff,
      disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton]
    simp [*]

theorem bSet_sum (s : Finset ι) (P Q : ι → Finset (ZMod N)) (sub : T ⊆ C) :
    ((bSet s P Q C T).card : ℚ) = ∑ i ∈ marksB s (trim C P) (trim C Q),
      matchValue (P i ∩ C) (Q i ∩ C) T := by
  unfold matchValue
  rw [sum_ind_eq]
  congr 2
  ext i
  simp only [mem_bSet,mem_filter,Matches]
  have iff0 : Disjoint (Q i) T ↔ Disjoint (Q i ∩ C) T := by
    refine ⟨fun h => h.mono_left inter_subset_left,fun h => disjoint_left.mpr ?_⟩
    intro x hx xt
    exact disjoint_left.mp h (mem_inter.mpr ⟨hx,sub xt⟩) xt
  rw [iff0]

set_option maxHeartbeats 800000 in
theorem Face.sum_B (h : Face A s P Q z n C a b c d) :
    (bSet s P Q C {c}).card + (bSet s P Q C {b,c,d}).card +
      (bSet s P Q C {d}).card + (bSet s P Q C {a,c,d}).card =
    (bSet s P Q C {a,c}).card + (bSet s P Q C {b,c}).card +
      (bSet s P Q C {b,d}).card + (bSet s P Q C {a,d}).card +
      (bSet s P Q C {c,d}).card := by
  apply Nat.cast_injective (R:=ℚ)
  simp only [Nat.cast_add]
  have flow := sum_congr (show marksB s (trim C P) (trim C Q) = _ from rfl)
    (fun _ hi => matchValue_flow h.letters (h.pattern_B hi))
  simp only [sum_add_distrib] at flow
  rw [bSet_sum _ _ _ (by simp [h.core]),bSet_sum _ _ _ (by simp [h.core]),
    bSet_sum _ _ _ (by simp [h.core]),bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff])]
  exact flow

end
end Research.Modulus.SignedRows
