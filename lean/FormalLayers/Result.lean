import FormalLayers.Concrete
import FormalLayers.Residual
import FormalLayers.All

/-! Section 8. This theorem uses the classification inequalities and the
two exceptional-center statements from §6 as explicit inputs. The proof
constructs every length coordinate and verifies all inequalities before
invoking the kernel-checked contradictions for 6 through 99. -/
namespace FormalLayers
open Research.Modulus.SignedRows

/-- The finite contradictions stated directly in terms of normalized rows. -/
theorem impossible_profiles {n : ℕ} (hn : 6 ≤ n) (hhi : n ≤ 99) {x : Var → ℝ}
    (he : ExchangeProfile n x) (hl : LengthProfile n x) (ht : TailProfile n x) : False :=
  impossible n hn hhi x (profiles_feasible x hn he hl ht)

/-- No small counterexample once the §6 profile and center hypotheses hold. -/
theorem no_small {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (board : Board A) (hn : 6 ≤ A.card) (hhi : A.card ≤ 99) (hm : M < 2^A.card)
    (he : ExchangeProfile A.card (FormalExchange.profile A))
    (ht : TailCenters A (FormalExchange.profile A)) : False := by
  obtain ⟨he',hl,ht'⟩ := concrete_profiles board hn hm he ht
  exact impossible_profiles hn hhi he' hl ht'

#print axioms impossible_profiles
#print axioms no_small
end FormalLayers
