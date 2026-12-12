import FormalOptimum.Spacing

/-! The quotient size bound from the injectivity of outside subset sums. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

open Orbit Deletion
variable {C D S T : Finset (ZMod M)} {g x y z : ZMod M}

variable [NeZero M]

/-- Every cycle forces both a divisibility condition and an exponential
lower bound on the order of the quotient. -/
theorem coset_bound (h : Stable A C) (nonempty : C.Nonempty) :
    (2^C.card-1) ∣ M ∧ (2^C.card-1)*2^(A \ C).card ≤ M := by
  obtain ⟨g,hg⟩ := nonempty
  let H := AddSubgroup.zmultiples g
  let f (z : H × Cube (A \ C)) := z.1.val + z.2.val.val.sum
  have inj : Function.Injective f := by
    rintro ⟨x,S⟩ ⟨y,T⟩ same
    change x.val + S.val.val.sum = y.val + T.val.val.sum at same
    have eq : S.val.val.sum - T.val.val.sum = y.val - x.val := by
      linear_combination same
    have sub : S = T := Subtype.ext (outside_distinct h hg (Deletion.subset S)
      (Deletion.subset T) (eq.symm ▸ H.sub_mem y.prop x.prop))
    subst T
    have : x = y := Subtype.ext (add_right_cancel same)
    rw [this]
  have count := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_zmultiples,Fintype.card_coe,card_powerset,
    ZMod.card] at count
  rw [← core_order h hg,Nat.add_sub_cancel]
  exact ⟨Orbit.order_divides g,count⟩

/-- A cycle strictly longer than its complement forces the exact
modulus even without the main classification. -/
theorem coset_exact (h : Stable A C) (large : 2 ≤ C.card)
    (more : (A \ C).card < C.card) (short : M < 2^A.card) :
    M = (2^C.card-1)*2^(A \ C).card := by
  let r := C.card
  let t := (A \ C).card
  obtain ⟨div,bound⟩ := coset_bound h (card_pos.mp (by omega))
  obtain ⟨q,eq⟩ := div
  have power : 2^A.card = 2^r*2^t := by
    rw [← pow_add,add_comm r t,show t+r = A.card from card_sdiff_add_card_eq_card h.sub]
  have low : 2^t < 2^r-1 := by
    by_cases zero : t = 0
    · have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ r from large)
      rw [zero,pow_zero]
      omega
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+1 ≤ r from more)
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ t by omega)
    rw [pow_succ] at le
    omega
  apply le_antisymm _ bound
  change M ≤ (2^r-1)*2^t
  change M = (2^r-1)*q at eq
  by_contra! gt
  have qbig : 2^t+1 ≤ q := by
    by_contra! sm
    exact gt.not_ge (eq.trans_le (Nat.mul_le_mul_left _ (by omega)))
  have big := Nat.mul_le_mul_left (2^r-1) qbig
  rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,one_mul,← eq] at big
  omega

end
#print axioms coset_bound
#print axioms coset_exact
end FormalOptimum
