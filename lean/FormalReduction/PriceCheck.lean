import FormalReduction.Pricing

/-!
Closed arithmetic checks for the four-label argument. This file
contains no search assumptions or native-compiled decisions.
-/

namespace Research.Modulus.Path

def safety (t : Step) : Prop :=
  Feasible t → cost t < 20 →
    Fits t ∧ (cost t < 16 → Test (26,2) t ∧ Test (29,3) t)

instance (t : Step) : Decidable (safety t) := by unfold safety; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rectangle : ∀ i : Fin 39, ∀ j : Fin 20,
    safety ((i.val : ℤ)+12,(j.val : ℤ)-12) := by decide +kernel

theorem finite_prices {t : Step} (ok : Feasible t) :
    Fits t ∧ (cost t < 16 → ∀ a, Secondary a → Test a t) := by
  by_cases b : cost t < 20
  · have limits := compact_range b ok
    let i : Fin 39 := ⟨(t.1-12).toNat,by omega⟩
    let j : Fin 20 := ⟨(t.2+12).toNat,by omega⟩
    have e : ((i.val : ℤ)+12,(j.val : ℤ)-12) = t := by
      apply Prod.ext <;> dsimp only [i,j] <;> omega
    have tested := rectangle i j
    rw [e] at tested
    obtain ⟨fits,small⟩ := tested ok b
    refine ⟨fits,?_⟩
    intro low a ha
    rcases ha with rfl | rfl
    · exact (small low).1
    · exact (small low).2
  exact ⟨high_cost_fits (by omega),fun h => False.elim (by omega)⟩

end Research.Modulus.Path

#print axioms Research.Modulus.Path.finite_prices
