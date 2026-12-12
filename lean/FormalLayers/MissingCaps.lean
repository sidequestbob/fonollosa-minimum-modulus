import FormalLayers.MatchCaps

/-! E3, E5--E7, including the endpoint and helper-dependent proper terms.
All uses of a bound are guarded by its specified class condition. -/
namespace FormalLayers
open Finset
noncomputable section
variable {n : ℕ} (x : Var → ℝ) (w : Row → ℝ)

def properSeparated (n : ℕ) (x : Var → ℝ) (j : ℤ) :=
  weightedMass n x (-1) j (fun t r =>
    if t = 0 then (4:ℝ)^r / (Nat.choose (2*r-j.toNat) r : ℝ) else 0)

def endingMass (n : ℕ) (x : Var → ℝ) (j : ℤ) :=
  weightedMass n x (-1) j (fun t r => if t=2 ∨ r<j.toNat then 1 else 0)

lemma capMass_missing (n : ℕ) (j : ℤ) :
    capMass n x w (-1) j =
      w (.cap (-1) j .separation) * weightedMass n x (-1) j (sepWeight (-1)) +
      w (.cap (-1) j .twos) * countAt n x (-1) j 2 +
      w (.cap (-1) j .mass) * higherMass n x (-1) j +
      w (.cap (-1) j .slope) * (higherMass n x (-1) j + (3/512)*countAt n x (-1) j 2) +
      gate (1 ≤ j) * (w (.cap (-1) j .proper) * properPart n x (-1) j +
        w (.cap (-1) j .properSep) * properSeparated n x j) +
      gate (2 ≤ j) * (w (.cap (-1) j .endpoint) * endingMass n x j +
        w (.cap (-1) j .joint) * higherMass n x (-1) j) := by
  simp only [capMass,countAt,higherMass,properPart,properSeparated,endingMass,weightedMass,
    mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun tr _ => ?_
  have h₀ : (-1:ℤ) ≠ 0 := by decide
  by_cases hr : tr.2 = 2 <;>
    simp only [massLimits,sepWeight,if_neg h₀,hr,if_true,if_false,eval_append,eval_cons,eval_gate,
      eval_empty,binom_eq_choose,Int.cast_pow,Int.cast_ofNat,Nat.cast_ofNat,Int.cast_one,
      Nat.cast_one,add_zero,div_one,← gate_mul,gate_and] <;> ring

lemma missing_pair (j : ℤ) :
    evalCol (classLimits (-1) j) w =
      -w (.cap (-1) j .separation) -
      w (.cap (-1) j .twos) * (if 3 ≤ j then 2 else 3) -
      w (.cap (-1) j .mass) * (67/256) -
      w (.cap (-1) j .slope) * (137/512) -
      gate (1 ≤ j) * (w (.cap (-1) j .proper) * helperLimit j + w (.cap (-1) j .properSep)) -
      gate (2 ≤ j) * (w (.cap (-1) j .endpoint) * (9/64) +
        w (.cap (-1) j .joint) * (9/64 + helperLimit j)) := by
  simp only [classLimits,show (-1:ℤ) ≠ 0 by decide,if_false,if_true,eval_append,
    eval_cons,eval_empty,Int.cast_ite,Int.cast_neg,Int.cast_one,Int.cast_ofNat,
    Nat.cast_one,Nat.cast_ofNat,div_one,add_zero,helperLimit,gate]
  split_ifs <;> try omega
  all_goals
    simp only [eval_append,eval_cons,eval_empty,Int.cast_neg,Int.cast_one,Int.cast_ofNat,
      Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,div_one,add_zero]
    ring

lemma classCap_missing (n : ℕ) (j : ℤ) :
    classCap n x w (-1) j =
      w (.cap (-1) j .separation) * (weightedMass n x (-1) j (sepWeight (-1)) - unmatched x j) +
      w (.cap (-1) j .twos) * (countAt n x (-1) j 2 -
        (if 3 ≤ j then 2 else 3)*unmatched x j) +
      w (.cap (-1) j .mass) * (higherMass n x (-1) j -
        ((67/256 + 0)*unmatched x j - 0*countAt n x (-1) j 2)) +
      w (.cap (-1) j .slope) * (higherMass n x (-1) j -
        ((67/256 + 3/512)*unmatched x j - (3/512)*countAt n x (-1) j 2)) +
      gate (1 ≤ j) * (w (.cap (-1) j .proper) *
        (properPart n x (-1) j - helperLimit j * unmatched x j) +
        w (.cap (-1) j .properSep) * (properSeparated n x j - unmatched x j)) +
      gate (2 ≤ j) * (w (.cap (-1) j .endpoint) * (endingMass n x j - 9/64 * unmatched x j) +
        w (.cap (-1) j .joint) * (higherMass n x (-1) j -
          (9/64 + helperLimit j)*unmatched x j)) := by
  rw [classCap,capMass_missing,missing_pair]
  unfold unmatched
  ring

lemma capMissing_le (hw : Admissible w) (he : ExchangeProfile n x) (j : ℤ)
    (hj : (-1,j) ∈ higherClasses) : classCap n x w (-1) j ≤ 0 := by
  rw [classCap_missing]
  refine add_nonpos (add_nonpos (add_nonpos (add_nonpos (add_nonpos
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.separation (-1) j hj)))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.missingTwo j hj))))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.missingMass j hj 0 (.inl rfl)))))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.missingMass j hj (3/512) (.inr rfl))))) ?_) ?_
  · exact guarded fun h => add_nonpos
      (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.properLimit j hj h)))
      (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.properSep j hj h)))
  · exact guarded fun h => add_nonpos
      (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.endpoints j hj h)))
      (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.joint j hj h)))

lemma caps_le (hw : Admissible w) (he : ExchangeProfile n x) :
    (∑ c ∈ higherClasses.toFinset, classCap n x w c.1 c.2) ≤ 0 := by
  refine sum_nonpos fun ⟨m,j⟩ h => ?_
  have hj := List.mem_toFinset.mp h
  have hm : m = 0 ∨ m = -1 := by
    exact (show ∀ c ∈ higherClasses, c.1 = 0 ∨ c.1 = -1 from by decide) _ hj
  rcases hm with rfl | rfl
  · exact capMatch_le x w hw he j hj
  · exact capMissing_le x w hw he j hj

end
#print axioms caps_le
end FormalLayers
