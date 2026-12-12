import FormalReduction.Affine

/-! Counting distinct affine images by the symmetries of one representative. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}


abbrev Params (M : ℕ) := (ZMod M)ˣ × ZMod M
abbrev Images (A : Finset (ZMod M)) := {B : Finset (ZMod M) // AffineEquivalent A B}

def act (p : Params M) (A : Finset (ZMod M)) : Finset (ZMod M) :=
  A.image (fun x => p.1.val*x+p.2)

abbrev Stab (A : Finset (ZMod M)) := {p : Params M // act p A = A}

def compose (p q : Params M) : Params M :=
  (p.1*q.1,p.1.val*q.2+p.2)

def undo (p : Params M) : Params M :=
  (p.1⁻¹,-((p.1⁻¹).val*p.2))

lemma comp_act (p q : Params M) :
    act (compose p q) A = act p (act q A) := by
  simp only [act,compose,Units.val_mul,image_image]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

lemma undo_left (p q : Params M) : compose (undo p) (compose p q) = q := by
  ext <;> simp [compose,undo,mul_add,← mul_assoc]

lemma undo_right (p q : Params M) : compose p (compose (undo p) q) = q := by
  ext <;> simp [compose,undo,mul_add,← mul_assoc]

lemma undo_act (p : Params M) : act (undo p) (act p A) = A := by
  simp only [act,undo,image_image]
  have e : (fun x : ZMod M => (p.1⁻¹).val*x + -((p.1⁻¹).val*p.2)) ∘
      (fun x => p.1.val*x+p.2) = id := by
    funext x
    simp [mul_add, ← mul_assoc]
  rw [e,image_id]

lemma act_of_image (B : Images A) : ∃ p : Params M, act p A = B.val := by
  obtain ⟨u,v,unit,he⟩ := B.property
  exact ⟨(unit.unit,v),he⟩

def home (B : Images A) : Params M := (act_of_image B).choose

lemma home_act (B : Images A) : act (home B) A = B.val := (act_of_image B).choose_spec

def point (p : Params M) (A : Finset (ZMod M)) : Images A :=
  ⟨act p A,p.1.val,p.2,p.1.isUnit,rfl⟩

def liftPair (A : Finset (ZMod M)) (z : Images A × Stab A) : Params M :=
  compose (home z.1) z.2.val

lemma lift_act (t : Images A × Stab A) : act (liftPair A t) A = t.1.val := by
  rw [liftPair,comp_act,t.2.property,home_act]

lemma bijective_lift (A : Finset (ZMod M)) : Function.Bijective (liftPair A) := by
  constructor
  · rintro ⟨B,p⟩ ⟨C,q⟩ h
    have e : B = C := Subtype.ext ((lift_act (B,p)).symm.trans
      ((congrArg (fun r => act r A) h).trans (lift_act (C,q))))
    subst C
    have s := congrArg (compose (undo (home B))) h
    change compose _ (compose (home B) p.val) = compose _ (compose (home B) q.val) at s
    rw [undo_left,undo_left] at s
    rw [show p = q from Subtype.ext s]
  · intro p
    let B := point p A
    have eq : act p A = B.val := rfl
    have back : act (compose (undo (home B)) p) A = A := by
      rw [comp_act, eq, ← home_act B, undo_act]
    exact ⟨(B,⟨_,back⟩),undo_right _ _⟩

lemma images_times_stab [NeZero M] (A : Finset (ZMod M)) :
    Nat.card (Images A) * Nat.card (Stab A) = M*M.totient := by
  have h := Nat.card_congr (Equiv.ofBijective (liftPair A) (bijective_lift A))
  rw [Nat.card_prod] at h
  rw [h,Params,Nat.card_prod,Nat.card_zmod,Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient,mul_comm]

lemma stab_one (trivial : ∀ u v : ZMod M, IsUnit u →
    A.image (fun x => u*x+v) = A → u = 1 ∧ v = 0) : Nat.card (Stab A) = 1 := by
  let e : Stab A := ⟨(1,0),by simp [act]⟩
  have only (p : Stab A) : p = e := by
    obtain ⟨hp,hq⟩ := trivial p.val.1.val p.val.2 p.val.1.isUnit p.property
    exact Subtype.ext (Prod.ext (Units.ext hp) hq)
  let _ : Unique (Stab A) := ⟨⟨e⟩,only⟩
  exact Nat.card_unique

end
#print axioms images_times_stab
#print axioms stab_one
end FormalOptimum
