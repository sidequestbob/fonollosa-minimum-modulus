import FormalRows.Face

/-!
Balanced assignments have positive residual sizes and at most two B rows.
For three B rows of a common orientation, their three different exterior
displacements would require three different singletons on a two-set.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}

theorem Face.oriented_count (h : Face A s P Q z n C a b c d)
    (sub : T ⊆ C) (size : T.card = 2)
    (o : Oriented A (chosen s P Q C T) (trim C P) (trim C Q) n) :
    (bSet s P Q C T).card ≤ 2 := by
  by_contra! no
  have bound : (bSet s P Q C T).card ≤ 3 := o.count
  have three : (bSet s P Q C T).card = 3 := by omega
  have shape (k : ι) (hk : k ∈ bSet s P Q C T) :
      P k ∩ C ∈ T.powersetCard 1 ∧ Q k ∩ C = C \ T := by
    have ck := (mem_B.mp hk).1
    have sk := chosen_subset ck
    have m := (mem_chosen.mp ck).2
    have := h.split sk
    have := h.rev.split sk
    have := o.one _ hk
    have := o.two hk
    have := (o.B_size hk).1
    have := card_sdiff_of_subset sub
    have := h.size
    exact ⟨mem_powersetCard.mpr ⟨m.1,by omega⟩,eq_of_subset_of_card_le m.negative (by omega)⟩
  have small : (bSet s P Q C T).card ≤ (T.powersetCard 1).card := by
    apply card_le_card_of_injOn (fun i => P i ∩ C)
    · exact fun _ hi => (shape _ hi).1
    · intro i hi j hj eq
      by_contra ne
      apply o.different three hi hj ne
      exact h.same_residual (chosen_subset (mem_B.mp hi).1) (chosen_subset (mem_B.mp hj).1)
        eq ((shape _ hi).2.trans (shape _ hj).2.symm)
  simp [size] at small
  omega

theorem Face.balanced (h : Face A s P Q z n C a b c d)
    (sub : T ⊆ C) (size : T.card = 2) :
    Balanced A (chosen s P Q C T) (trim C P) (trim C Q) n where
  toCell := h.cell sub
  positive i hi := by
    have := h.capacity hi
    have := (h.cell sub).rank i hi
    omega
  negative i hi := by
    have := h.rev.capacity (T:=C \ T) (i:=i) (by rw [chosen_symm _ _ _ sub]; exact hi)
    have := (h.cell sub).rank i hi
    have := card_sdiff_of_subset sub
    have := h.size
    omega
  top := by
    rcases (h.cell sub).orientation with f | f | ⟨e,_,_⟩
    · exact h.oriented_count sub size f
    · change (bSet s P Q C T).card ≤ 2
      rw [← bSet_rev s P Q sub]
      apply h.rev.oriented_count sdiff_subset (by rw [card_sdiff_of_subset sub,h.size,size])
      rw [chosen_symm _ _ _ sub]
      exact f
    · exact e.le

theorem Face.center [NeZero N] (h : Face A s P Q z n C a b c d) :
    Center (siteW s P Q C {c,d}) (aSet s P Q n C {c,d}).card (bSet s P Q C {c,d}).card
      (siteC s P Q C {c,d}) :=
  (h.balanced (T:={c,d}) (by simp [h.core,insert_subset_iff,singleton_subset_iff])
    (card_pair h.letters.2.2.2.2.2)).center

end
end Research.Modulus.SignedRows
