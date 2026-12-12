import FormalReduction.Boundary
import FormalReduction.Exception

/-!
The unrestricted conclusions of the reduction. Each theorem below
requiring the remaining injective base statement takes it as an
explicit argument.
-/

namespace Research.Modulus
open Finset

variable {N : ℕ} {A : Finset (ZMod N)}

/-- Sufficiency of the binary branch, at every allowed deficit. -/
theorem BinaryForm.valid (form : BinaryForm A) (hn : 2 ≤ A.card) : Valid A := by
  obtain ⟨j,_,eq,bound,aff⟩ := form
  exact aff.symm.valid (valid_binary_of_deficit hn eq bound)

/-- Sufficiency of the even exceptional branch. -/
theorem EvenException.valid (form : EvenException A) (hn : 4 ≤ A.card) : Valid A := by
  obtain ⟨even,h,rfl,eq,aff⟩ := form
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ A.card-1 by omega)
  have : NeZero h := ⟨by omega⟩
  apply aff.symm.valid
  apply (even_exception_valid_iff eq (by omega)).mpr
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ A.card)]

/-- Necessary and sufficient conditions below the cube for all
boards of size at least six, conditional only on the injective base. -/
theorem classification_iff (base : InjectiveBaseTheorem)
    (hN : 0 < N) (hn : 6 ≤ A.card) (short : N < 2^A.card) :
    Valid A ↔ BinaryForm A ∨ EvenException A := by
  refine ⟨classification_of_injective_base base smallReduction_proved hN hn short, ?_⟩
  rintro (binary | exceptional)
  · exact binary.valid (by omega)
  · exact exceptional.valid (by omega)

/-- The original lower bound with no small-board premises. -/
theorem minimum_from_injective (base : InjectiveBaseTheorem) : MinimumConjecture :=
  minimum_of_injective_base base smallReduction_proved

/-- The threshold is achieved and is the least possible positive
modulus. The upper construction requires no classification input. -/
theorem least_modulus_from_injective (base : InjectiveBaseTheorem)
    (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {M : ℕ | 0 < M ∧ ∃ B : Finset (ZMod M), B.card = n ∧ Valid B}
      (threshold n) := by
  refine ⟨threshold_attained n hn,?_⟩
  rintro M ⟨hm,B,size,hv⟩
  exact le_of_not_gt (fun lt => minimum_from_injective base n M hn hm lt B size hv)

/-- The exact minimum unconditionally for the direct small range. -/
theorem least_modulus_small (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 5) :
    IsLeast {M : ℕ | 0 < M ∧ ∃ B : Finset (ZMod M), B.card = n ∧ Valid B}
      (threshold n) := by
  refine ⟨threshold_attained n lo,?_⟩
  rintro M ⟨hm,B,size,hv⟩
  subst n
  by_cases lt : M < 2^B.card
  · exact Small.small_minimum hm lo hi lt hv
  · exact le_trans (Nat.sub_le _ _) (le_of_not_gt lt)

end Research.Modulus

#print axioms Research.Modulus.classification_iff
#print axioms Research.Modulus.minimum_from_injective
#print axioms Research.Modulus.least_modulus_from_injective
#print axioms Research.Modulus.least_modulus_small
