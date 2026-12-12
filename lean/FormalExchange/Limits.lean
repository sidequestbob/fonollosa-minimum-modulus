import FormalExchange.Common

/-! E6 and E7 after averaging both orientations within each class. -/
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M] {j m : ℤ}

lemma proper_and_separation (board : Board A) (tag : helpTag A b a = j) (pos : 1 ≤ j) :
    properHigh A b a ≤ helperLimit j ∧ rowWeight A (sepProper j) b a ≤ 1 := by
  rcases tag_positive tag pos with ⟨h,_⟩|⟨h,_⟩
  · exact pointwise_proper board h pos
  · rw [properHigh_swap,rowWeight_swap]
    exact pointwise_proper board h pos

lemma joint_and_endpoints (board : Board A) (tag : helpTag A b a = j) (pos : 1 ≤ j) :
    rowWeight A (shortWeight j) b a ≤ 9/64 ∧ totalHigh A b a ≤ 9/64 + helperLimit j := by
  rcases tag_positive tag pos with ⟨h,_⟩|⟨h,_⟩
  · exact pointwise_joint board h pos
  · rw [rowWeight_swap,totalHigh_swap]
    exact pointwise_joint board h pos

lemma twos_large (board : Board A) (tag : helpTag A b a = j) (big : 3 ≤ j) :
    (rankRows A b a 2).card ≤ 2 := by
  rcases tag_positive tag (by omega) with ⟨h,_⟩|⟨h,_⟩
  · exact twos_oriented board h big
  · rw [rankRows_swap]
    exact twos_oriented board h big

theorem proper_limit (board : Board A) (m j : ℤ) (pos : 1 ≤ j) :
    properPart A.card (profile A) m j ≤ helperLimit j * frac (profile A) m j := by
  rw [proper_identity board,← avg_const]
  exact avg_le fun _ _ _ _ e => (proper_and_separation board (congrArg Prod.snd e) pos).1

theorem proper_sep (board : Board A) (m j : ℤ) (pos : 1 ≤ j) :
    weightedMass A.card (profile A) m j (sepProper j) ≤ frac (profile A) m j := by
  rw [weighted_identity board,← one_mul (frac _ _ _), ← avg_const]
  exact avg_le fun _ _ _ _ e => (proper_and_separation board (congrArg Prod.snd e) pos).2

theorem endpoints (board : Board A) (m j : ℤ) (pos : 1 ≤ j) :
    weightedMass A.card (profile A) m j (shortWeight j) ≤ 9/64 * frac (profile A) m j := by
  rw [weighted_identity board, ← avg_const]
  exact avg_le fun _ _ _ _ e => (joint_and_endpoints board (congrArg Prod.snd e) pos).1

theorem joint (board : Board A) (m j : ℤ) (pos : 1 ≤ j) :
    higherMass A.card (profile A) m j ≤ (9/64 + helperLimit j) * frac (profile A) m j := by
  rw [mass_identity board, ← avg_const]
  exact avg_le fun _ _ _ _ e => (joint_and_endpoints board (congrArg Prod.snd e) pos).2

end
#print axioms joint
end FormalExchange
