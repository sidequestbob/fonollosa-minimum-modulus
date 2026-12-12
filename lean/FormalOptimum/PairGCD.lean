import FormalReduction.Affine
import Mathlib.Data.Nat.GCD.Basic

/-! Exact classes of binary differences under multiplication by units. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}


variable {i r d : ℕ} {x y : ZMod M}

def divisor (x : ZMod M) : ℕ := M.gcd x.val

lemma divisor_cast (m : ℕ) : divisor (m : ZMod M) = M.gcd m := by
  rw [divisor,ZMod.val_natCast,Nat.gcd_comm,← Nat.gcd_rec]

lemma divisor_mul [NeZero M] (hu : IsUnit u) (x : ZMod M) :
    divisor (u*x) = divisor x := by
  have cop : u.val.Coprime M := (ZMod.isUnit_iff_coprime u.val M).mp (by simpa)
  rw [divisor,divisor,ZMod.val_mul,Nat.gcd_comm,← Nat.gcd_rec,
    cop.gcd_mul_left_cancel_right]

lemma divisor_neg [NeZero M] (x : ZMod M) : divisor (-x) = divisor x := by
  simpa using divisor_mul (isUnit_one.neg : IsUnit (-1 : ZMod M)) x

lemma divisor_unit [NeZero M] (hu : IsUnit u) : divisor u = 1 := by
  rw [divisor,Nat.gcd_comm]
  exact (ZMod.isUnit_iff_coprime u.val M).mp (by simpa)

lemma unit_repr [NeZero M] (x : ZMod M) :
    ∃ a : (ZMod M)ˣ, x = a.val*(divisor x : ZMod M) := by
  obtain ⟨d,dvd,a,unit,e⟩ := ZMod.eq_unit_mul_divisor x
  have cls : divisor x = d := by
    rw [e,divisor_mul unit,divisor_cast,Nat.gcd_eq_right dvd]
  exact ⟨unit.unit,by rw [cls]; exact e⟩

lemma unit_equiv [NeZero M] (same : divisor x = divisor y) :
    ∃ a : ZMod M, IsUnit a ∧ x = a*y := by
  obtain ⟨p,hp⟩ := unit_repr x
  obtain ⟨q,hq⟩ := unit_repr y
  refine ⟨p.val*(q⁻¹).val,p.isUnit.mul (q⁻¹).isUnit,?_⟩
  rw [same] at hp
  rw [hq,mul_assoc,← mul_assoc (q⁻¹).val,Units.inv_mul,one_mul,hp]

lemma divisor_full [NeZero M] (x : ZMod M) : divisor x = M ↔ x = 0 := by
  rw [divisor,Nat.gcd_eq_left_iff_dvd,← ZMod.natCast_eq_zero_iff,
    ZMod.natCast_zmod_val]

lemma mersenne_coprime (hd : 0 < d) (i : ℕ) : Nat.Coprime (2^i) (2^d-1) := by
  apply Nat.Coprime.pow_left
  apply Nat.coprime_two_left.mpr
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ]
  have : 0 < 2^a := by positivity
  exact ⟨2^a-1,by omega⟩

lemma gcd_factored (hr : 0 < r) (hd : 0 < d) (j i : ℕ) :
    (2^j*(2^r-1)).gcd (2^i*(2^d-1)) =
      2^(min i j)*(2^(r.gcd d)-1) := by
  rcases le_total i j with ij | ji
  · rw [min_eq_left ij,
      show 2^j = 2^i*2^(j-i) by rw [← pow_add,Nat.add_sub_of_le ij],
      mul_assoc,Nat.gcd_mul_left,Nat.gcd_comm,
      (mersenne_coprime hd (j-i)).gcd_mul_left_cancel_right,
      Nat.gcd_comm, Nat.pow_sub_one_gcd_pow_sub_one]
  · rw [min_eq_right ji,
      show 2^i = 2^j*2^(i-j) by rw [← pow_add,Nat.add_sub_of_le ji],
      mul_assoc (2^j) (2^(i-j)),Nat.gcd_mul_left,
      (mersenne_coprime hr (i-j)).gcd_mul_left_cancel_right,
      Nat.pow_sub_one_gcd_pow_sub_one]

lemma difference_value (hr : 0 < r) (hd : 0 < d) (eq : M = 2^j*(2^r-1)) (i : ℕ) :
    divisor ((2 : ZMod M)^(i+d) - 2^i) = 2^(min i j)*(2^(r.gcd d)-1) := by
  have cast : ((2^i*(2^d-1) : ℕ) : ZMod M) = 2^(i+d)-2^i := by
    rw [Nat.cast_mul,Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),Nat.cast_one,
      Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_sub,mul_one]
  rw [← cast,divisor_cast,eq,gcd_factored hr hd]

end
#print axioms difference_value
#print axioms unit_equiv
end FormalOptimum
