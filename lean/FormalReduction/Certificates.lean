import FormalReduction.Small

/-!
The small ranges. Each closed statement is decided by kernel
reduction of natural number arithmetic and list operations.
The implications needed for the search are proved independently.
-/

namespace Research.Modulus.Small

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem three_labels : emptyRange 2 4 2 = true := by decide +kernel
theorem four_labels : emptyRange 3 8 4 = true := by decide +kernel
theorem five_labels_A : emptyRange 4 16 6 = true := by decide +kernel
theorem five_labels_B : emptyRange 4 22 3 = true := by decide +kernel
theorem five_labels_C : emptyRange 4 25 3 = true := by decide +kernel
theorem five_labels_29 : emptyRange 4 29 1 = true := by decide +kernel

theorem fifth_28 : classified 28 = true := by decide +kernel
theorem fifth_30 : classified 30 = true := by decide +kernel
theorem fifth_31 : classified 31 = true := by decide +kernel

end Research.Modulus.Small

#print axioms Research.Modulus.Small.fifth_30
