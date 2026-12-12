import FormalRows.Local

/-!
A single distinguished row ab - cd, the high family crossing it, and
the local data on assignments of the four core labels.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}

def aSet (s : Finset ι) (P Q : ι → Finset (ZMod N)) (n : ι → ℕ) (C T : Finset (ZMod N)) :=
  marksA (chosen s P Q C T) (trim C P) (trim C Q) n

def bSet (s : Finset ι) (P Q : ι → Finset (ZMod N)) (C T : Finset (ZMod N)) :=
  marksB (chosen s P Q C T) (trim C P) (trim C Q)

def siteC (s : Finset ι) (P Q : ι → Finset (ZMod N)) (C T : Finset (ZMod N)) : Prop :=
  HasC (chosen s P Q C T) (trim C P) (trim C Q)

def siteW (s : Finset ι) (P Q : ι → Finset (ZMod N)) (C T : Finset (ZMod N)) : ℚ :=
  score (chosen s P Q C T) (trim C P) (trim C Q)

theorem aSet_rev (s : Finset ι) (P Q : ι → Finset (ZMod N)) (n : ι → ℕ)
    (sub : T ⊆ C) : aSet s Q P n C (C \ T) = aSet s P Q n C T := by
  rw [aSet,aSet,chosen_symm _ _ _ sub,marksA_symm]

theorem bSet_rev (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (sub : T ⊆ C) : bSet s Q P C (C \ T) = bSet s P Q C T := by
  rw [bSet,bSet,chosen_symm _ _ _ sub,marksB_symm]

theorem siteC_rev (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (sub : T ⊆ C) : siteC s Q P C (C \ T) ↔ siteC s P Q C T := by
  rw [siteC,siteC,chosen_symm _ _ _ sub,hasC_symm]

theorem siteW_rev (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (sub : T ⊆ C) : siteW s Q P C (C \ T) = siteW s P Q C T := by
  rw [siteW,siteW,chosen_symm _ _ _ sub,score_symm]

structure Face (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (z : ZMod N) (n : ι → ℕ) (C : Finset (ZMod N)) (a b c d : ZMod N) :
    Prop extends High A s P Q z where
  letters : Four a b c d
  core : C = {a,b,c,d}
  meets : Meets s P Q {a,b} {c,d}
  original : ∀ i ∈ s, n i = (P i).card

theorem Face.size (h : Face A s P Q z n C a b c d) : C.card = 4 := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h.letters
  simp [h.core,ab,ac,ad,bc,bd,cd]

theorem Face.rev (h : Face A s P Q z n C a b c d) : Face A s Q P (-z) n C c d a b := by
  refine ⟨h.toHigh.symm,?_,?_,h.meets.symm,fun i hi => (h.original i hi).trans (h.bal i hi)⟩
  · have := h.letters
    unfold Four at *
    grind only
  · rw [h.core]
    ext x
    simp only [mem_insert,mem_singleton]
    tauto

theorem Face.swapP (h : Face A s P Q z n C a b c d) : Face A s P Q z n C b a c d := by
  refine ⟨h.toHigh,?_,?_,?_,h.original⟩
  · have := h.letters
    unfold Four at *
    grind only
  · rw [h.core,insert_comm]
  · rw [pair_comm]; exact h.meets

theorem Face.swapQ (h : Face A s P Q z n C a b c d) : Face A s P Q z n C a b d c := by
  refine ⟨h.toHigh,?_,?_,?_,h.original⟩
  · have := h.letters
    unfold Four at *
    grind only
  · rw [h.core,pair_comm c d]
  · rw [pair_comm d c]; exact h.meets

theorem Face.member (h : Face A s P Q z n C a b c d) (hi : i ∈ s) :
    c ∈ P i ∩ C ∨ d ∈ P i ∩ C := by
  obtain ⟨x,hx,xp⟩ := not_disjoint_iff.mp (h.meets i hi).2
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [h.core,xp]

theorem Face.use (h : Face A s P Q z n C a b c d) (hi : i ∈ s) :
    1 ≤ (P i ∩ C).card := card_pos.mpr (by
  rcases h.member hi with e | e <;> exact ⟨_,e⟩)

theorem Face.split (h : Face A s P Q z n C a b c d) (hi : i ∈ s) :
    (trim C P i).card + (P i ∩ C).card = n i := by
  rw [h.original i hi,trim_card]

theorem Face.capacity (h : Face A s P Q z n C a b c d)
    (hi : i ∈ chosen s P Q C T) :
    n i ≤ (trim C P i).card + T.card := by
  have := h.split (chosen_subset hi)
  have := card_le_card (mem_chosen.mp hi).2.1
  omega

theorem Face.cell (h : Face A s P Q z n C a b c d) (sub : T ⊆ C) :
    Cell A (chosen s P Q C T) (trim C P) (trim C Q) n where
  toRows := h.rows C T
  board := h.board
  cross := h.cross.chosen C T
  rank i hi := by rw [h.original i (chosen_subset hi)]; exact h.big _ (chosen_subset hi)
  lp i hi := by
    have := h.split (chosen_subset hi)
    have := h.use (chosen_subset hi)
    omega
  lq i hi := by
    have := h.rev.split (chosen_subset hi)
    have := h.rev.use (chosen_subset hi)
    omega
  lower i hi := by
    have := h.split (chosen_subset hi)
    have := h.rev.split (chosen_subset hi)
    have := (mem_chosen.mp hi).2.size sub
    have := h.size
    omega
  full := by
    refine ⟨z - disp T (C \ T),?_⟩
    intro i hi eq
    obtain ⟨p,q⟩ := h.fill sub hi (by
      have := h.size
      have := h.original i (chosen_subset hi)
      have := h.bal i (chosen_subset hi)
      omega)
    rw [h.residual C (chosen_subset hi),p,q]

end
end Research.Modulus.SignedRows
