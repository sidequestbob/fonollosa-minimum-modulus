import FormalExchange.Balanced
import FormalRows.Main

/-! The sharp estimates on every cyclic board, including the rank-two adjustment. -/
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M]

theorem sharp_of_board (board : Board A) : Sharp A where
  twos h bal := h.rank_two_count board bal
  bound h bal big e he := by
    rcases he with rfl | rfl
    · simpa only [zero_mul,add_zero,sub_zero] using h.balanced_small board bal big
    · exact h.balanced_slope board bal big

theorem nine_of_large (board : Board A) (hn : 100 ≤ A.card) (hM : M ≤ 2^A.card) :
    ∃ c : ZMod M, 9 ≤ (domain A c).card :=
  nine_arrows board (unassisted board (sharp_of_board board)) hn hM

end
#print axioms nine_of_large
end FormalExchange
