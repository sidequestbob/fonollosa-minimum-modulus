import FormalSteps.Ten
import FormalExchange.RankValue

/-! The unconditional exchange-profile calculation from the local restrictions of Sections 2 through 5. -/
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M]

theorem Layout.profile_bounds (h : Layout A) : ExchangeProfile A.card (profile A) where
  fracBounds := classP_unit A
  massBounds := classMass_unit h.board.valid
  exchangeBounds := exchangeMass_unit h.board.valid
  triBounds := tri_unit h.board h.noFour h.size
  rank := rank_identity h.board h.six
  total := fraction_total h.board h.six h.size
  helpers := fraction_helpers h.board h.six
  orderThree := order_three h.board
  separation m j _ := FormalExchange.separation h.board m j
  matchTwo j _ := match_two h.board j
  matchThree j _ := match_three h.board (sharp_of_board h.board) j
  matchMass j _ := match_mass h.board (sharp_of_board h.board) j
  missingTwo j _ := missing_two h.board (sharp_of_board h.board) j
  missingMass j _ := missing_mass h.board (sharp_of_board h.board) j
  properLimit j _ := proper_limit h.board (-1) j
  properSep j _ := proper_sep h.board (-1) j
  endpoints j _ k := FormalExchange.endpoints h.board (-1) j (by omega)
  joint j _ k := FormalExchange.joint h.board (-1) j (by omega)
  siblings := FormalExchange.siblings h.board h.six
  triangle := FormalSteps.triangle h.board h.noFour h.size
  isolated := isolated_estimate h.board h.noFour h.size
  last _ big _ := FormalSteps.last h.board h.noFour h.size big
  domain := domains h.board h.noFour h.six h.pack h.size
  five := FormalSteps.five h.board h.noFour h.pack h.size
  six := FormalSteps.six h.board h.noFour h.six h.pack h.size
  together _ := FormalSteps.together h.board h.noFour h.six h.pack h.size
  small sm := (small_equality h.board h.noFour h.size sm).le
  noneSix := h.noneSix
  oneSix := h.oneSix
  excludeFive := h.excludeFive
  pathMin _ _ := h.pathMin
  pathMax _ _ := h.pathMax
  four := h.atTenFour
  three := h.atTenThree

end
#print axioms Layout.profile_bounds
end FormalSteps
