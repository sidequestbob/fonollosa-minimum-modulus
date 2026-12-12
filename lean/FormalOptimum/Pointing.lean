import FormalOptimum.Minimum

/-! Counting pointed sets by translating their distinguished label to zero. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}


abbrev AllValid (n M : ℕ) := {A : Finset (ZMod M) // A.card = n ∧ Valid A}
abbrev AtZero (n M : ℕ) := {A : Finset (ZMod M) // A.card = n ∧ Valid A ∧ 0 ∈ A}

def shiftBy (v : ZMod M) (A : Finset (ZMod M)) := A.image (fun z => z+v)

lemma shifted (v : ZMod M) (A : Finset (ZMod M)) : AffineEquivalent A (shiftBy v A) :=
  ⟨1,v,isUnit_one,by simp [shiftBy]⟩

lemma shift_shift (v : ZMod M) (A : Finset (ZMod M)) :
    shiftBy (-v) (shiftBy v A) = A := by
  simp only [shiftBy,image_image,Function.comp_def,add_neg_cancel_right]
  exact image_id

def pointAtZero (p : Σ A : AllValid n M, ↥A.val) : AtZero n M × ZMod M :=
  let v := p.2.val
  let A := p.1.val
  let e := shifted (-v) A
  (⟨shiftBy (-v) A,e.card_eq.symm.trans p.1.property.1,e.valid p.1.property.2,
    mem_image.mpr ⟨v,p.2.property,add_neg_cancel _⟩⟩,v)

def unpoint (p : AtZero n M × ZMod M) : Σ A : AllValid n M, ↥A.val :=
  let v := p.2
  let A := p.1.val
  let e := shifted v A
  ⟨⟨shiftBy v A,e.card_eq.symm.trans p.1.property.1,e.valid p.1.property.2.1⟩,
    ⟨v,mem_image.mpr ⟨0,p.1.property.2.2,zero_add _⟩⟩⟩

lemma point_inj : Function.Injective (pointAtZero (n:=n) (M:=M)) := by
  rintro ⟨⟨A,hA⟩,⟨a,ha⟩⟩ ⟨⟨B,hB⟩,⟨b,hb⟩⟩ eq
  have ab : a = b := congrArg Prod.snd eq
  subst b
  have same : shiftBy (-a) A = shiftBy (-a) B := congrArg (fun p => p.1.val) eq
  have full : A = B := by
    exact (shift_shift (-a) A).symm.trans
      ((congrArg (shiftBy (- -a)) same).trans (shift_shift (-a) B))
  subst B
  rfl

lemma point_onto : Function.Surjective (pointAtZero (n:=n) (M:=M)) := by
  intro p
  refine ⟨unpoint p,Prod.ext (Subtype.ext ?_) rfl⟩
  exact shift_shift p.2 p.1.val

lemma count_pointed [NeZero M] (n : ℕ) :
    count n M * n = Nat.card (AtZero n M) * M := by
  let e : (Σ A : AllValid n M, ↥A.val) ≃ AtZero n M × ZMod M :=
    Equiv.ofBijective pointAtZero ⟨point_inj,point_onto⟩
  have eq := Nat.card_congr e
  rw [Nat.card_prod,Nat.card_zmod] at eq
  rw [← eq,Nat.card_eq_fintype_card,Fintype.card_sigma]
  have value (a : AllValid n M) : Fintype.card ↥a.val = n := by
    rw [Fintype.card_coe,a.property.1]
  simp only [value,sum_const,card_univ,smul_eq_mul]
  change Nat.card (AllValid n M) * n = _
  rw [Nat.card_eq_fintype_card]

end
#print axioms count_pointed
end FormalOptimum
