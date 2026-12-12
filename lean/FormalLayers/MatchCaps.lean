import FormalLayers.Sparse

/-! E3--E4, including both choices of the slope parameter in the proper
match case. -/
namespace FormalLayers
open Finset
noncomputable section
variable {n : ℕ} (x : Var → ℝ) (w : Row → ℝ)

def capMass (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (m j : ℤ) :=
  ∑ tr ∈ higherRanks n m j, x (.mass m j tr.1 tr.2) * evalCol (massLimits m j tr.1 tr.2) w

def classCap (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (m j : ℤ) :=
  frac x m j * evalCol (classLimits m j) w + capMass n x w m j

lemma capMass_match (n : ℕ) (j : ℤ) :
    capMass n x w 0 j =
      w (.cap 0 j .separation) * weightedMass n x 0 j (sepWeight 0) +
      w (.cap 0 j .twos) * countAt n x 0 j 2 +
      w (.cap 0 j .threes) * (countAt n x 0 j 3 + 2*countAt n x 0 j 2) +
      w (.cap 0 j .mass) * (higherMass n x 0 j - (1/12-67/1024)*countAt n x 0 j 2) +
      w (.cap 0 j .slope) * (higherMass n x 0 j - (1/12-67/1024)*countAt n x 0 j 2 +
        (3/2048)*countAt n x 0 j 3) := by
  simp only [capMass,countAt,higherMass,weightedMass,mul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun tr _ => ?_
  simp only [massLimits,sepWeight,if_true,eval_append,eval_cons,eval_empty,
    binom_eq_choose,Int.cast_pow,Int.cast_ofNat,add_zero]
  split_ifs <;> try omega
  all_goals
    simp_all only [eval_cons,eval_empty,Int.cast_one,Int.cast_ofNat,
      Nat.cast_one,Nat.cast_ofNat,add_zero,div_one]
    ring

lemma classCap_match (n : ℕ) (j : ℤ) :
    classCap n x w 0 j =
      w (.cap 0 j .separation) * (weightedMass n x 0 j (sepWeight 0) - frac x 0 j) +
      w (.cap 0 j .twos) * (countAt n x 0 j 2 - frac x 0 j) +
      w (.cap 0 j .threes) * (countAt n x 0 j 3 + 2*countAt n x 0 j 2 -
        (3-(j:ℝ))*frac x 0 j) +
      w (.cap 0 j .mass) * (higherMass n x 0 j -
        ((67/256+0)/4*frac x 0 j - 0*countAt n x 0 j 3/4 +
          (1/12-67/1024)*countAt n x 0 j 2)) +
      w (.cap 0 j .slope) * (higherMass n x 0 j -
        ((67/256+3/512)/4*frac x 0 j - (3/512)*countAt n x 0 j 3/4 +
          (1/12-67/1024)*countAt n x 0 j 2)) := by
  rw [classCap,capMass_match]
  simp only [classLimits,if_true,eval_cons,eval_empty,Int.cast_neg,Int.cast_sub,
    Int.cast_ofNat,Int.cast_one,Nat.cast_one,Nat.cast_ofNat,div_one,add_zero]
  ring

lemma capMatch_le (hw : Admissible w) (he : ExchangeProfile n x) (j : ℤ)
    (hj : (0,j) ∈ higherClasses) : classCap n x w 0 j ≤ 0 := by
  rw [classCap_match]
  exact add_nonpos (add_nonpos (add_nonpos (add_nonpos
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.separation 0 j hj)))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.matchTwo j hj))))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.matchThree j hj))))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.matchMass j hj 0 (.inl rfl)))))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.matchMass j hj (3/512) (.inr rfl))))

end
#print axioms capMatch_le
end FormalLayers
