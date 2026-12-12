import FormalRows.IncidenceA

/-!
The four one-sided edges. Three B rows leave no A rows on either incident
corner. They also exclude C at both corners and at the center, since that
row would need a single exterior label in all three exterior positive pairs.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}

theorem Face.positive_edge (h : Face A s P Q z n C a b c d)
    (hi : i ∈ chosen s P Q C {c}) : 2 ≤ (trim C P i).card := by
  have cap := h.capacity hi
  rw [card_singleton] at cap
  have := h.big i (chosen_subset hi)
  have := h.original i (chosen_subset hi)
  omega

theorem Face.edge_oriented (h : Face A s P Q z n C a b c d) :
    Oriented A (chosen s P Q C {c}) (trim C P) (trim C Q) n := by
  have cell := h.cell (T:={c}) (by simp [h.core])
  refine ⟨cell,?_⟩
  intro i hi
  have := (cell.B_size hi).2
  have := h.positive_edge (mem_B.mp hi).1
  omega

theorem Face.edge_22 (h : Face A s P Q z n C a b c d) :
    small22 (chosen s P Q C {c}) (trim C P) (trim C Q) = aSet s P Q n C {c} := by
  ext i
  simp only [aSet,marksA,small22,mem_filter]
  constructor
  · intro hi
    have cap := h.capacity hi.1
    rw [card_singleton] at cap
    have := h.big i (chosen_subset hi.1)
    have := h.original i (chosen_subset hi.1)
    exact ⟨hi,by omega⟩
  · exact And.left

theorem Face.edge_not_C (h : Face A s P Q z n C a b c d)
    (three : (bSet s P Q C {c}).card = 3) (mem : c ∈ T) : ¬ siteC s P Q C T := by
  rintro ⟨j,hj,p,q⟩
  obtain ⟨x,hx⟩ := card_eq_one.mp q
  apply h.edge_oriented.no_common three (x:=x)
  intro i hi
  have ci := (mem_B.mp hi).1
  have ne : i ≠ j := by
    rintro rfl
    have := h.positive_edge ci
    omega
  obtain ⟨y,hy,yj⟩ := h.cross.comparable (singleton_subset_iff.mpr mem) ci hj ne
  exact (show y = x by simpa [hx] using yj) ▸ hy

theorem Face.edge [NeZero N] (h : Face A s P Q z n C a b c d) :
    Edge (siteW s P Q C {c}) (bSet s P Q C {c}).card
      (aSet s P Q n C {a,c}).card (aSet s P Q n C {b,c}).card
      (siteC s P Q C {a,c}) (siteC s P Q C {b,c}) (siteC s P Q C {c,d}) := by
  classical
  have o := h.edge_oriented
  have no : ¬ siteC s P Q C {c} := by
    rintro ⟨i,hi,p,_⟩
    have := h.positive_edge hi
    omega
  have eq := h.edge_A.1
  have dj := h.edge_A.2
  have count : (aSet s P Q n C {c}).card =
      (aSet s P Q n C {a,c}).card + (aSet s P Q n C {b,c}).card := by
    rw [eq,card_union_of_disjoint dj]
  refine ⟨o.count,o.edge_bound no ?_,?_⟩
  · intro zero
    have lhs := o.edge_marked (fun _ hi => h.positive_edge hi) zero h.fixed_A
      (by rw [h.edge_22,eq]; exact subset_union_left)
    have rhs := o.edge_marked (fun _ hi => h.positive_edge hi) zero h.swapP.fixed_A
      (by rw [h.edge_22,eq]; exact subset_union_right)
    rw [h.edge_22,count,Nat.cast_add] at lhs rhs
    exact ⟨by linarith,by linarith⟩
  · intro three
    have zero : (aSet s P Q n C {c}).card = 0 := o.no_A three
    refine ⟨by omega,by omega,h.edge_not_C three (by simp),
      h.edge_not_C three (by simp),h.edge_not_C three (by simp)⟩

theorem Face.upper_edge [NeZero N] (h : Face A s P Q z n C a b c d) :
    Edge (siteW s P Q C {b,c,d}) (bSet s P Q C {b,c,d}).card
      (aSet s P Q n C {b,c}).card (aSet s P Q n C {b,d}).card
      (siteC s P Q C {b,c}) (siteC s P Q C {b,d}) (siteC s P Q C {c,d}) := by
  have edge := h.rev.edge.symm
  have e : ({b,c,d} : Finset _) ⊆ C := by simp [h.core]
  have x : ({b,c} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have y : ({b,d} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have r : ({c,d} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have diff := h.letters
  unfold Four at diff
  have ee : C \ {b,c,d} = {a} := by
    rw [h.core]; ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  have xx : C \ {b,c} = {d,a} := by
    rw [h.core]; ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  have yy : C \ {b,d} = {c,a} := by
    rw [h.core]; ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  have rr : C \ {c,d} = {a,b} := by
    rw [h.core]; ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  rw [← siteW_rev _ _ _ e,← bSet_rev _ _ _ e,← aSet_rev _ _ _ _ x,← aSet_rev _ _ _ _ y,
    ← siteC_rev _ _ _ x,← siteC_rev _ _ _ y,← siteC_rev _ _ _ r,ee,xx,yy,rr]
  exact edge

end
end Research.Modulus.SignedRows
