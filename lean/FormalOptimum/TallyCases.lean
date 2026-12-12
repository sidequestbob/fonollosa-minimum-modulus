import FormalOptimum.Tally

/-! Proof by reduction for the ten boundary parameters. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

set_option maxHeartbeats 0
set_option maxRecDepth 200000

lemma tally_2 : tally 2 2 1 = true := by decide +kernel

lemma tally_3 : tally 2 3 2 = true := by decide +kernel

lemma tally_6 : tally 3 6 6 = true := by decide +kernel

lemma tally_7 : tally 3 7 6 = true := by decide +kernel

lemma tally_12 : tally 4 12 16 = true := by decide +kernel

lemma tally_14 : tally 4 14 32 = true := by decide +kernel

lemma tally_15 : tally 4 15 40 = true := by decide +kernel

lemma tally_28 : tally 5 28 60 = true := by decide +kernel

lemma tally_30 : tally 5 30 200 = true := by decide +kernel

lemma tally_31 : tally 5 31 30 = true := by decide +kernel

end
#print axioms tally_30
end FormalOptimum
