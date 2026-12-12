import FormalOptimum.FindCycle

/-! Return tests at nonminimal orders with two through five labels. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

open Orbit Deletion
variable {C D S T : Finset (ZMod M)} {g x y z : ZMod M}


set_option maxHeartbeats 0
set_option maxRecDepth 200000

lemma returned_3 : hasCycle 2 2 3 = true := by decide +kernel

lemma returned_7 : hasCycle 3 3 7 = true := by decide +kernel

lemma returned_14 : hasCycle 3 4 14 = true := by decide +kernel

lemma returned_15 : hasCycle 4 4 15 = true := by decide +kernel

lemma returned_30 : hasCycle 4 5 30 = true := by decide +kernel

lemma returned_31 : hasCycle 5 5 31 = true := by decide +kernel

end
#print axioms returned_30
end FormalOptimum
