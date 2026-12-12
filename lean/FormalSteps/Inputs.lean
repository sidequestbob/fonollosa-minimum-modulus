import FormalSteps.Weight
import FormalSteps.Packing
import FormalDomains.Domains

/-! The domain disjointness theorem bounds the contributions of all large centers. -/
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {r : ℕ}

theorem packing_of_board (board : Board A) (short : M < 2^A.card) : Packing A where
  incidence := FormalDomains.incidence_three board short
  separation := FormalDomains.disjoint_domains board short

lemma amount_heads (A : Finset (ZMod M)) (F : ZMod M → Finset (ZMod M)) (r : ℕ) :
    amount A F r = ∑ c ∈ heads A r, ((F c).card:ℝ) := by
  rw [amount,heads,sum_filter]
  refine sum_congr rfl fun c _ => ?_
  unfold atSize
  split <;> simp

lemma amount_zero {F : ZMod M → Finset (ZMod M)} (h : heads A r = ∅) :
    amount A F r = 0 := by rw [amount_heads,h,sum_empty]

lemma inputs_heads (A : Finset (ZMod M)) (r : ℕ) :
    inputs A r = r * ((heads A r).card:ℝ) := by
  rw [inputs,amount_heads]
  exact_mod_cast sum_heads A r

lemma five_identity (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I5 (profile A) = 5 * ((heads A 5).card:ℝ) := by
  rw [exact_five board noFour size,inputs_heads]
  norm_num

lemma six_identity (board : Board A) (noFour : NoFour A) (six : SixBound A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I6 (profile A) = 6 * ((heads A 6).card:ℝ) := by
  rw [exact_six board noFour six size,inputs_heads]
  norm_num

lemma h6_identity (board : Board A) (noFour : NoFour A) (six : SixBound A) (size : 2 ≤ A.card) :
    H6 A.card (profile A) = ((heads A 6).card:ℝ) := by
  rw [H6,six_identity board noFour six size]
  ring

lemma five (board : Board A) (noFour : NoFour A) (p : Packing A) (size : 2 ≤ A.card) :
    I5 (profile A) ≤ (5:ℝ)*↑(A.card/5)/(pairs A.card:ℝ) := by
  rw [le_div_iff₀ (pairs_positive size),mul_comm,five_identity board noFour size]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (p.limit (by decide))) (by norm_num)

lemma six (board : Board A) (noFour : NoFour A) (six : SixBound A) (p : Packing A)
    (size : 2 ≤ A.card) : I6 (profile A) ≤ (6:ℝ)*↑(A.card/6)/(pairs A.card:ℝ) := by
  rw [le_div_iff₀ (pairs_positive size),mul_comm,six_identity board noFour six size]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (p.limit (by decide))) (by norm_num)

lemma together (board : Board A) (noFour : NoFour A) (six : SixBound A) (p : Packing A)
    (size : 2 ≤ A.card) :
    (pairs A.card:ℝ)*(I5 (profile A)/5 + I6 (profile A)/6) ≤ (↑(A.card/5):ℝ) := by
  rw [mul_add,← mul_div_assoc,← mul_div_assoc,five_identity board noFour size,
    six_identity board noFour six size,mul_div_cancel_left₀ _ (by norm_num),
    mul_div_cancel_left₀ _ (by norm_num)]
  exact_mod_cast p.joint

theorem domains (board : Board A) (noFour : NoFour A) (six : SixBound A)
    (p : Packing A) (size : 2 ≤ A.card) :
    paid (profile A) ≤ (A.card:ℝ)/(pairs A.card:ℝ) := by
  rw [le_div_iff₀ (pairs_positive size),mul_comm]
  apply le_trans (paid_bound board noFour six size)
  rw [inputs_heads,inputs_heads,inputs_heads,inputs_heads]
  norm_num
  have g : ((heads A 3).card:ℝ) + 4*(heads A 4).card + 5*(heads A 5).card +
      6*(heads A 6).card ≤ (A.card:ℝ) := by exact_mod_cast p.weight six
  linarith

end
end FormalSteps
