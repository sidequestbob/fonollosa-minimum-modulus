import FormalRows.BalancedFace

/-!
Each A row occurs at the center, one corner and the two edges meeting
that corner. A corner's A rows have a common exterior displacement.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}

theorem mem_aSet : i ∈ aSet s P Q n C T ↔
    i ∈ marksA s (trim C P) (trim C Q) n ∧ Matches C T (P i) (Q i) := by
  simp only [aSet,mem_A,mem_chosen]
  tauto

theorem mem_bSet : i ∈ bSet s P Q C T ↔
    i ∈ marksB s (trim C P) (trim C Q) ∧ Matches C T (P i) (Q i) := by
  simp only [bSet,mem_B,mem_chosen]
  tauto

theorem matches_core {L R : Finset (ZMod N)} (sub : T ⊆ C) :
    Matches C T L R ↔ L ∩ C ⊆ T ∧ R ∩ C ⊆ C \ T := by
  refine ⟨fun h => ⟨h.1,h.negative⟩,fun h => ⟨h.1,disjoint_left.mpr ?_⟩⟩
  intro x hx xt
  exact (mem_sdiff.mp (h.2 (mem_inter.mpr ⟨hx,sub xt⟩))).2 xt

theorem Face.singleton_core (h : Face A s P Q z n C a b c d) (hi : i ∈ s)
    (p : (trim C P i).card = 2) (rank : n i = 3) :
    ∃ x, (x = c ∨ x = d) ∧ P i ∩ C = {x} := by
  have := h.split hi
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (P i ∩ C).card = 1 by omega)
  have := h.member hi
  rw [hx,mem_singleton,mem_singleton] at this
  exact ⟨x,by grind only,hx⟩

theorem Face.a_pattern (h : Face A s P Q z n C a b c d)
    (hi : i ∈ marksA s (trim C P) (trim C Q) n) :
    ∃ x y, (x = c ∨ x = d) ∧ (y = a ∨ y = b) ∧ P i ∩ C = {x} ∧ Q i ∩ C = {y} ∧
      ∀ T ⊆ C, i ∈ aSet s P Q n C T ↔ x ∈ T ∧ y ∉ T := by
  obtain ⟨si,p,q,r⟩ := mem_A.mp hi
  obtain ⟨x,hx,px⟩ := h.singleton_core si p r
  obtain ⟨y,hy,qy⟩ := h.rev.singleton_core si q r
  refine ⟨x,y,hx,hy,px,qy,?_⟩
  intro T sub
  have yc : y ∈ C := (mem_inter.mp (show y ∈ Q i ∩ C by rw [qy]; simp)).2
  simp only [mem_aSet,hi,true_and,matches_core sub,px,qy,singleton_subset_iff,mem_sdiff,yc]

theorem Face.fixed_A (h : Face A s P Q z n C a b c d) :
    Fixed A (aSet s P Q n C {a,c}) (trim C P) (trim C Q) (z - disp {c} {b}) := by
  have sub : aSet s P Q n C {a,c} ⊆ s := fun _ hi => (mem_A.mp (mem_aSet.mp hi).1).1
  have both (k : ι) (hk : k ∈ aSet s P Q n C {a,c}) : P k ∩ C = {c} ∧ Q k ∩ C = {b} := by
    obtain ⟨x,y,xs,ys,px,qy,pattern⟩ := h.a_pattern (mem_aSet.mp hk).1
    have mem := (pattern {a,c} (by simp [h.core,insert_subset_iff,singleton_subset_iff])).mp hk
    have diff := h.letters
    simp only [Four,mem_insert,mem_singleton] at diff mem
    grind only
  exact (h.toFixed.mono sub).trim_of_common (fun k hk => (both k hk).1) (fun k hk => (both k hk).2)

theorem Face.corner [NeZero N] (h : Face A s P Q z n C a b c d) :
    Corner (siteW s P Q C {a,c}) (aSet s P Q n C {a,c}).card (bSet s P Q C {a,c}).card
      (siteC s P Q C {a,c}) :=
  (h.balanced (T:={a,c}) (by simp [h.core,insert_subset_iff,singleton_subset_iff])
    (card_pair h.letters.2.1)).corner h.fixed_A

theorem Face.edge_A [DecidableEq ι] (h : Face A s P Q z n C a b c d) :
    aSet s P Q n C {c} = aSet s P Q n C {a,c} ∪ aSet s P Q n C {b,c} ∧
    Disjoint (aSet s P Q n C {a,c}) (aSet s P Q n C {b,c}) := by
  have sa : ({a,c} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have sb : ({b,c} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have sc : ({c} : Finset _) ⊆ C := by simp [h.core]
  have diff := h.letters
  unfold Four at diff
  constructor
  · ext i
    by_cases hi : i ∈ marksA s (trim C P) (trim C Q) n
    · obtain ⟨x,y,xs,ys,_,_,pattern⟩ := h.a_pattern hi
      simp only [mem_union,pattern _ sa,pattern _ sb,pattern _ sc,mem_insert,mem_singleton]
      grind only
    · simp [mem_aSet,hi]
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,y,_,ys,_,_,pattern⟩ := h.a_pattern (mem_aSet.mp hi).1
    rw [pattern _ sa] at hi
    rw [pattern _ sb] at hj
    simp only [mem_insert,mem_singleton] at hi hj
    grind only

theorem Face.center_A [DecidableEq ι] (h : Face A s P Q z n C a b c d) :
    aSet s P Q n C {c,d} = aSet s P Q n C {c} ∪ aSet s P Q n C {d} ∧
    Disjoint (aSet s P Q n C {c}) (aSet s P Q n C {d}) := by
  have sc : ({c} : Finset _) ⊆ C := by simp [h.core]
  have sd : ({d} : Finset _) ⊆ C := by simp [h.core]
  have ss : ({c,d} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have diff := h.letters
  unfold Four at diff
  constructor
  · ext i
    by_cases hi : i ∈ marksA s (trim C P) (trim C Q) n
    · obtain ⟨x,y,xs,ys,_,_,pattern⟩ := h.a_pattern hi
      simp only [mem_union,pattern _ sc,pattern _ sd,pattern _ ss,mem_insert,mem_singleton]
      grind only
    · simp [mem_aSet,hi]
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,y,_,_,_,_,pattern⟩ := h.a_pattern (mem_aSet.mp hi).1
    rw [pattern _ sc] at hi
    rw [pattern _ sd] at hj
    simp only [mem_singleton] at hi hj
    grind only

theorem Face.sum_A (h : Face A s P Q z n C a b c d) :
    (aSet s P Q n C {c,d}).card =
      (aSet s P Q n C {a,c}).card + (aSet s P Q n C {b,c}).card +
      (aSet s P Q n C {b,d}).card + (aSet s P Q n C {a,d}).card := by
  classical
  rw [h.center_A.1,card_union_of_disjoint h.center_A.2,
    h.edge_A.1,card_union_of_disjoint h.edge_A.2,
    h.swapQ.swapP.edge_A.1,card_union_of_disjoint h.swapQ.swapP.edge_A.2]
  omega

end
end Research.Modulus.SignedRows
