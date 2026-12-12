import FormalExchange.Arrows
import FormalLayers.ExchangeProfile

/-! The two exceptional center configurations needed for the pivot tails.
A center is required only when the corresponding right-hand side is positive.
All conditions refer to §6 data alone. -/
namespace FormalLayers
open Finset FormalExchange
noncomputable section

structure TailCenters {M : ℕ} (A : Finset (ZMod M)) (x : Var → ℝ) : Prop where
  triangle : A.card = 7 → 0 < x .tri → 21 * x .tri ≤ 3 ∧
    ∃ c, (domain A c).card = 5 ∧ (triangles A c).card = 3 ∧
      ∀ b ∈ domain A c, step c b ∈ domain A c → b ∈ triangles A c
  six : (A.card = 10 ∨ A.card = 12) → 0 < H6 A.card x →
    ∃ c, (domain A c).card = 6 ∧
      (∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c) ∧
      (((domain A c).filter (fun b => step c b ∈ domain A c)).card:ℝ) =
        (pairs A.card:ℝ) * singleMatch x 4 ∧ H6 A.card x = 1

end
end FormalLayers
