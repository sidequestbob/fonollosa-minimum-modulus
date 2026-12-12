import FormalSteps.Bridge
import FormalDomains.Main
import FormalReduction.Result
import FormalLayers.Statement

/-!
# Fonollosa's minimum-modulus conjecture

All statements in this file are unconditional. The least-modulus statements
cover both the finset definition and arbitrary indexed multiplicity vectors.
The proof also classifies all valid sets of size at least six below 2^n.
-/

namespace Fonollosa

open Finset Research.Modulus Research.Modulus.SignedRows
open FormalCenters FormalExchange FormalSteps

/-- After antipodal descent, only the odd binary cycle or the even
exception can remain. No condition on the factorization of M is needed. -/
theorem injective_classification : InjectiveBaseTheorem := by
  intro M A pos hn short valid inj
  let _ : NeZero M := ⟨pos.ne'⟩
  have board : Board A := ⟨valid,fun _ hb _ ha e => inj hb ha e⟩
  change BasicForms A
  by_contra miss
  have noFour := no_four_of_nonbasic board short miss
  have few := (centers_of_no_four board short noFour).2
  obtain ⟨_,_,ne,hc,range⟩ := two_required board hn short miss
  exact FormalDomains.two_centers board short few ne hc range

/-- Classification up to multiplication by a unit and translation. -/
theorem classification {M : ℕ} {A : Finset (ZMod M)}
    (pos : 0 < M) (hn : 6 ≤ A.card) (short : M < 2^A.card) :
    Valid A ↔ BinaryForm A ∨ EvenException A :=
  classification_iff injective_classification pos hn short

theorem lower_bound : MinimumConjecture :=
  minimum_from_injective injective_classification

/-- The lower bound with explicit multiplication in ZMod M. -/
theorem min_modulus :
    ∀ n M : ℕ, 2 ≤ n → 0 < M → M < 2^n - 2^(Nat.log 2 n) →
      ∀ A : Finset (ZMod M), A.card = n →
        ¬ (∀ w : ZMod M → ℕ, (∑ a ∈ A, w a) = A.card →
          (∑ a ∈ A, (w a : ZMod M) * a) = (∑ a ∈ A, a) → ∀ a ∈ A, w a = 1) := by
  intro n M hn hm lt A size h
  apply lower_bound n M hn hm lt A size
  intro w length total
  exact h w length (by simpa only [nsmul_eq_mul] using total)

/-- Exact attainment and minimality for sets of n distinct residues. -/
theorem least_modulus (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {M : ℕ | 0 < M ∧ ∃ A : Finset (ZMod M), A.card = n ∧ Valid A}
      (2^n - 2^(Nat.log 2 n)) :=
  least_modulus_from_injective injective_classification n hn

/-- The same theorem without any project-specific predicate in the statement.
The coefficient condition itself forces the n labels to be distinct. -/
theorem minimum_modulus (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {M : ℕ | 2 ≤ M ∧ ∃ f : Fin n → ZMod M,
      ∀ w : Fin n → ℕ, (∑ i, w i) = n →
        (∑ i, w i • f i) = (∑ i, f i) → ∀ i, w i = 1}
      (2^n - 2^(Nat.log 2 n)) :=
  (coefficient_least_iff n hn).mpr (least_modulus n hn)

/-- The original laboratory size is an instance of the uniform theorem. -/
theorem eleven :
    IsLeast {M : ℕ | 0 < M ∧ ∃ A : Finset (ZMod M), A.card = 11 ∧ Valid A} 2040 := by
  have value : 2^11 - 2^(Nat.log 2 11) = 2040 := by decide +kernel
  rw [← value]
  exact least_modulus 11 (by decide)

#print axioms injective_classification
#print axioms classification
#print axioms lower_bound
#print axioms min_modulus
#print axioms least_modulus
#print axioms minimum_modulus
#print axioms eleven

end Fonollosa
