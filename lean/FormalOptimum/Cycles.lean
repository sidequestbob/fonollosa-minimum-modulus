import FormalOptimum.Action
import FormalOptimum.Rigidity

/-! Mersenne cycles and their rotational symmetries. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}


lemma unit_two (cyclic : M+1 = 2^n) (len : 1 ≤ n) : IsUnit (2 : ZMod M) := by
  have inv : (2 : ZMod M) * 2^(n-1) = 1 := by
    rw [← pow_succ',Nat.sub_add_cancel len]
    have wrap := binary_wrap (m:=M) (r:=n) (j:=0) (by simpa)
    simpa using wrap
  exact IsUnit.of_mul_eq_one _ inv

lemma closed_mul (closed : ∀ x ∈ A, x+x ∈ A) {x : ZMod M} (hx : x ∈ A)
    (i : ℕ) : 2^i*x ∈ A := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ',mul_assoc,two_mul]
    exact closed _ ih

lemma odd_stab_size (hn : 3 ≤ n) (cyclic : M+1 = 2^n) :
    Nat.card (Stab (binaryCoins n M)) = n := by
  let B := binaryCoins n M
  have eq : M + 2^0 = 2^n := by simpa
  have small : 2^0 ≤ n := by rw [pow_zero]; omega
  have char (p : Stab B) : p.val.2 = 0 ∧ p.val.1.val ∈ B :=
    binary_stabilizer hn eq small p.val.1.isUnit p.property
  let key : Stab B → B := fun p => ⟨p.val.1.val,(char p).2⟩
  have inj : Function.Injective key := by
    intro p q e
    exact Subtype.ext (Prod.ext (Units.ext (congrArg Subtype.val e))
      ((char p).1.trans (char q).1.symm))
  have onto : Function.Surjective key := by
    rintro ⟨x,hx⟩
    obtain ⟨i,_,rfl⟩ := mem_binaryCoins.mp hx
    have unit := (unit_two cyclic (by omega)).pow i
    let p : Params M := (unit.unit,0)
    have closed (x) (hx : x ∈ B) : x+x ∈ B := by
      simpa using binary_closed eq (by omega) x hx
    have fix : act p B = B := by
      change B.image (fun x => 2^i*x+0) = B
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        rw [add_zero]
        exact closed_mul closed hy i
      · rw [card_image_of_injective _ (affine_injective unit 0)]
    exact ⟨⟨p,fix⟩,Subtype.ext rfl⟩
  have size : B.card = n := binaryCoins_card_of_large
    (large_binary_modulus eq (by omega))
  exact (Nat.card_congr (Equiv.ofBijective key ⟨inj,onto⟩)).trans
    (by rw [Nat.card_eq_fintype_card,Fintype.card_coe,size])

lemma odd_images (hn : 3 ≤ n) (cyclic : M+1 = 2^n) :
    Nat.card (Images (binaryCoins n M)) * n = M*M.totient := by
  have high := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  let _ : NeZero M := ⟨by omega⟩
  have h := images_times_stab (binaryCoins n M)
  rwa [odd_stab_size hn cyclic] at h

end
#print axioms odd_images
end FormalOptimum
