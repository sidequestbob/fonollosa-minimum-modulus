import FormalSteps.Reindex
import FormalSteps.Triangle

/-! Counting the three kinds of active orientations without loss from averaging. -/
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {r j : ℕ}

def amount (A : Finset (ZMod M)) (F : ZMod M → Finset (ZMod M)) (r : ℕ) : ℝ :=
  ∑ c : ZMod M, ((atSize A c r (F c)).card:ℝ)

abbrev isolatedCount (A : Finset (ZMod M)) := amount A (isolated A)
abbrev pathCount (A : Finset (ZMod M)) := amount A (initial A)
abbrev middleCount (A : Finset (ZMod M)) := amount A (middle A)

lemma amount_nonnegative (A : Finset (ZMod M)) (F : ZMod M → Finset (ZMod M)) (r : ℕ) :
    0 ≤ amount A F r := sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma amount_above (six : SixBound A) (F : ZMod M → Finset (ZMod M)) (hi : 6 < r) :
    amount A F r = 0 := by
  apply sum_eq_zero
  intro c _
  have := six c
  simp [atSize,show (domain A c).card ≠ r by omega]

lemma no_middle (board : Board A) (noFour : NoFour A) (big : 6 ≤ r) :
    middleCount A r = 0 := by
  apply sum_eq_zero
  intro c _
  unfold atSize
  split_ifs with h
  · rw [middle_empty board noFour (by omega),card_empty,Nat.cast_zero]
  · simp

lemma unmatched_count (board : Board A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (pairs A.card:ℝ) * unmatched (profile A) j =
      isolatedCount A (j+1) + pathCount A (j+2) := by
  rw [unmatched,count_by_center board size _ big,isolatedCount,pathCount,amount,amount,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [section_unmatched board c big]
  by_cases e : (domain A c).card = j+2
  · simp [atSize,e,initial_final board]
  · simp [atSize,e]

lemma matched_count (board : Board A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (pairs A.card:ℝ) * singleMatch (profile A) j =
      pathCount A (j+2) + middleCount A (j+3) := by
  rw [singleMatch,count_by_center board size _ big,pathCount,middleCount,amount,amount,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [section_matched board c big]
  by_cases e : (domain A c).card = j+3
  · simp [atSize,e]
  · simp [atSize,e]

lemma triangle_count (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * profile A .tri = middleCount A 5 := by
  have pos := pairs_positive size
  change _ * triFreq A = _
  rw [triFreq,mul_div_cancel₀ _ pos.ne']
  apply sum_congr rfl
  intro c _
  by_cases h : (domain A c).card = 5
  · rw [atSize,if_pos h,if_pos h,middle_eq board noFour (by omega)]
  · simp [h,atSize]

lemma matched_count' (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (pairs A.card:ℝ) * singleMatch (profile A) j =
      pathCount A (j+2) + (pairs A.card:ℝ) * (if j = 2 then profile A .tri else 0) := by
  rw [matched_count board size big]
  by_cases eq : j = 2
  · rw [if_pos eq,eq,triangle_count board noFour size]
  · rw [if_neg eq,mul_zero,no_middle board noFour (by omega)]

lemma total_triangles (board : Board A) (noFour : NoFour A) :
    2 * middleCount A 5 ≤ 3 * isolatedCount A 5 := by
  rw [middleCount,isolatedCount,amount,amount,mul_sum,mul_sum]
  apply sum_le_sum
  intro c _
  by_cases h : (domain A c).card = 5
  · rw [atSize,atSize,if_pos h,if_pos h]
    exact_mod_cast triangle_estimate board noFour h
  · simp [h,atSize]

end
end FormalSteps
