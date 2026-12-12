import FormalSteps.Layout
import FormalLayers.TailCenters

/-! The last two inequalities at ten and the positive triangle and six-center witnesses. -/
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M]
namespace Layout
variable (h : Layout A)
include h

theorem atTenFour (ten : A.card = 10) :
    (pairs A.card:ℝ) * I4' (profile A) + 8*H6 A.card (profile A) ≤ 8 := by
  have b := four_le h.board h.noFour h.size
  rw [inputs_heads,Nat.cast_ofNat] at b
  by_cases some : (heads A 6).Nonempty
  · rw [h.no_four some ten,card_empty,Nat.cast_zero] at b
    linarith only [b,h.oneSix (by omega)]
  · rw [h.hcount,not_nonempty_iff_eq_empty.mp some,card_empty,Nat.cast_zero]
    have lim := h.pack.limit (by decide : 4 ≤ 4)
    have bound : ((heads A 4).card:ℝ) ≤ 2 := by
      exact_mod_cast (show (heads A 4).card ≤ 2 by omega)
    linarith only [b,bound]

theorem atTenThree (ten : A.card = 10) :
    (pairs A.card:ℝ) * unmatched (profile A) 2 + 27*H6 A.card (profile A) ≤ 30 := by
  by_cases some : (heads A 6).Nonempty
  · rw [unmatch_two_counts h.board h.size,pathCount,amount_zero (h.no_four some ten)]
    have b := input_count h.board 3
    rw [inputs_heads,Nat.cast_ofNat] at b
    have r : ((heads A 3).card:ℝ) ≤ 1 := by exact_mod_cast h.pack.remaining h.board ten some
    have i : 0 ≤ pathCount A 3 := amount_nonnegative ..
    have j : 0 ≤ middleCount A 3 := amount_nonnegative ..
    linarith only [b,r,i,j,h.oneSix (by omega)]
  · rw [h.hcount,not_nonempty_iff_eq_empty.mp some,card_empty,Nat.cast_zero]
    have nn (m j : ℤ) : 0 ≤ frac (profile A) m j := (classP_unit A m j).1
    have bound := mul_le_mul_of_nonneg_left (paid_single (profile A) nn) (pairs_positive h.size).le
    have dom := (le_div_iff₀ (pairs_positive h.size)).mp
      (domains h.board h.noFour h.six h.pack h.size)
    have n : (A.card:ℝ) = 10 := by exact_mod_cast ten
    linarith only [bound,dom,n]

theorem tail_triangle (seven : A.card = 7) (positive : 0 < profile A .tri) :
    21 * profile A .tri ≤ 3 ∧ ∃ c, (domain A c).card = 5 ∧ (triangles A c).card = 3 ∧
      ∀ b ∈ domain A c, step c b ∈ domain A c → b ∈ triangles A c := by
  have k := triangle_count h.board h.noFour h.size
  have d : pairs A.card = 21 := by rw [seven]; decide
  rw [d,Nat.cast_ofNat,middleCount,amount_heads] at k
  have some : (heads A 5).Nonempty := by
    by_contra miss
    rw [not_nonempty_iff_eq_empty.mp miss,sum_empty] at k
    linarith
  have le := h.pack.limit (by decide : 4 ≤ 5)
  obtain ⟨c,eq⟩ := card_eq_one.mp (show (heads A 5).card = 1 by
    have := card_pos.mpr some; omega)
  have size := mem_heads.mp (show c ∈ heads A 5 by simp [eq])
  have t := (triangle_necessary h.board h.noFour size seven.le).1
  have e := middle_eq h.board h.noFour (show 4 ≤ (domain A c).card by omega)
  obtain ⟨_,f,_⟩ := middle_structure h.board h.noFour (by omega) (card_pos.mp (by omega :
    0 < (middle A c).card))
  rw [eq,sum_singleton,t,Nat.cast_ofNat] at k
  exact ⟨k.le,c,size,e ▸ t,fun b hb u => f ▸ mem_starts.mpr ⟨hb,u⟩⟩

theorem tail_six (n : A.card ≤ 14) (pos : 0 < H6 A.card (profile A)) :
    ∃ c, (domain A c).card = 6 ∧ Short A c ∧
      ((starts A c).card:ℝ) = (pairs A.card:ℝ) * singleMatch (profile A) 4 ∧
      H6 A.card (profile A) = 1 := by
  rw [h.hcount] at pos
  have some : 0 < (heads A 6).card := by exact_mod_cast pos
  have one := Nat.le_antisymm (h.at_most_one n) some
  obtain ⟨c,eq⟩ := card_eq_one.mp one
  have size := mem_heads.mp (show c ∈ heads A 6 by simp [eq])
  refine ⟨c,size,short_at_six h.board h.noFour size.ge,?_,?_⟩
  · rw [h.path_identity,eq,sum_singleton]
  · rw [h.hcount,one,Nat.cast_one]

theorem tails : TailCenters A (profile A) where
  triangle := h.tail_triangle
  six n := h.tail_six (by omega)

end Layout
end
#print axioms Layout.tails
end FormalSteps
