import FormalOptimum.PairGCD

/-! Subgroups of two cyclic elements whose orders have a common divisor. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

variable {C D S T : Finset (ZMod M)} {g x y z : ZMod M}

variable [NeZero M] {d : ℕ}

lemma div_order (g : ZMod M) : divisor g * addOrderOf g = M := by
  rw [divisor,← ZMod.natCast_zmod_val g,ZMod.addOrderOf_coe _ (NeZero.ne M),
    ZMod.natCast_zmod_val,Nat.mul_div_cancel' (Nat.gcd_dvd_left M g.val)]

lemma subgroup_by_divisor (hg : d ∣ addOrderOf g) :
    ((M/d : ℕ) : ZMod M) ∈ AddSubgroup.zmultiples g := by
  let H := AddSubgroup.zmultiples g
  obtain ⟨a,eq⟩ := unit_repr g
  have inside : (divisor g : ZMod M) ∈ H := by
    have mem := H.nsmul_mem (AddSubgroup.mem_zmultiples g) (a⁻¹).val.val
    rw [nsmul_eq_mul,ZMod.natCast_zmod_val] at mem
    have same : (a⁻¹).val*g = (divisor g : ZMod M) :=
      calc
        _ = (a⁻¹).val*(a.val*(divisor g : ZMod M)) := congrArg (fun z => (a⁻¹).val*z) eq
        _ = _ := by rw [← mul_assoc,Units.inv_mul,one_mul]
    exact same ▸ mem
  have size := div_order g
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hg (by
    by_contra! h
    rw [show addOrderOf g = 0 by omega,mul_zero] at size
    exact NeZero.ne M size.symm)
  obtain ⟨k,hk⟩ := hg
  have value : M/d = k * divisor g := by
    rw [hk] at size
    calc
      M/d = (divisor g * (d*k))/d := congrArg (· /d) size.symm
      _ = k * divisor g := by rw [mul_comm (divisor g),mul_assoc,Nat.mul_div_cancel_left _ hd]
  rw [value,Nat.cast_mul,← nsmul_eq_mul]
  exact H.nsmul_mem inside _

lemma common_element (gt : 1 < d) (hg : d ∣ addOrderOf g) (hy : d ∣ addOrderOf y) :
    ∃ z : ZMod M, z ≠ 0 ∧ z ∈ AddSubgroup.zmultiples g ∧ z ∈ AddSubgroup.zmultiples y := by
  refine ⟨_,?_,subgroup_by_divisor hg,subgroup_by_divisor hy⟩
  rw [Ne,ZMod.natCast_eq_zero_iff]
  have dvd : d ∣ M := by
    have size := div_order g
    exact size ▸ dvd_mul_of_dvd_right hg (divisor g)
  exact Nat.not_dvd_of_pos_of_lt
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) dvd) (by omega))
    (Nat.div_lt_self (NeZero.pos M) gt)

end
#print axioms common_element
end FormalOptimum
