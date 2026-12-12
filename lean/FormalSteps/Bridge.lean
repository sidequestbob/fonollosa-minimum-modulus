import FormalSteps.Profile
import FormalLayers.Result

/-! A possible nonbasic set has to contain two very large, distinct centers. -/
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M]

theorem obstruction (board : Board A) (hn : 6 ≤ A.card) (short : M < 2^A.card)
    (miss : ¬ BasicForms A) : ¬ Exclusive A := by
  intro exclusive
  have noFour := no_four_of_nonbasic board short miss
  have h := layout_of_exclusion board (by omega) short noFour exclusive
  by_cases large : 100 ≤ A.card
  · exact miss (basic_large board short large)
  · exact no_small board hn (by omega) short h.profile_bounds h.tails

theorem two_required (board : Board A) (hn : 6 ≤ A.card) (short : M < 2^A.card)
    (miss : ¬ BasicForms A) :
    ∃ c d : ZMod M, c ≠ d ∧ (domain A c).card = 6 ∧
      (((domain A d).card = 6 ∧ 10 ≤ A.card ∧ A.card ≤ 14) ∨
       ((domain A d).card = 5 ∧ 10 ≤ A.card ∧ A.card ≤ 12) ∨
       ((domain A d).card = 4 ∧ A.card = 10)) := by
  by_contra no
  exact obstruction board hn short miss (fun {c d} ne size allowed => no ⟨c,d,ne,size,allowed⟩)

theorem basic_outside (board : Board A) (hn : 6 ≤ A.card) (short : M < 2^A.card)
    (outside : A.card ≤ 9 ∨ 15 ≤ A.card) : BasicForms A := by
  by_contra miss
  obtain ⟨_,_,_,_,range⟩ := two_required board hn short miss
  omega

end
#print axioms two_required
#print axioms basic_outside
end FormalSteps
