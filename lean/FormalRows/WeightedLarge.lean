import FormalRows.Weights

/-!
The mixed (2,3) inversion charge. A marked row of weight two contributes
1/16 at cost 1/10. The extra charge 1/135 makes the ratio 135/232.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
variable {A : Finset (ZMod N)} {s t C : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N}

theorem Mixed.large (h : Mixed A s C P Q z z') (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    weighted s C P Q ≤ 135/232 := by
  let T := s.filter (fun i => i ∈ C ∧ (P i).card = 2)
  have sub : T ⊆ s := filter_subset _ _
  have tp (i : ι) (hi : i ∈ T) := (mem_filter.mp hi).2.2
  have tc (i : ι) (hi : i ∈ T) := (mem_filter.mp hi).2.1
  have tq (i : ι) (hi : i ∈ T) : (Q i).card = 3 := by
    rw [(h.small i (sub hi) (tc i hi)).2.1,tp i hi]
  have marked : Fixed A T P Q z :=
    ⟨h.toRows.mono sub,fun i hi => (h.small i (sub hi) (tc i hi)).2.2⟩
  have size (i : ι) (hi : i ∈ s) : 3 ≤ (Q i).card := by
    have := big i hi
    have := h.gain i hi
    omega
  have charge := charge23 h.toRows h.board h.cross big size marked sub tp tq (z':=z') (by
    intro i hi p q
    by_cases ci : i ∈ C
    · exact Or.inl (h.small i hi ci).2.2
    rcases h.other i hi ci with ⟨_,e⟩ | e
    · exact Or.inr e
    · omega)
  have slack_bound : (T.card : ℚ) * (1/135) ≤ slack s P Q := by
    apply le_trans _ charge
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    split <;> norm_num
  have bound : weighted s C P Q ≤ 135/232 * (1 - slack s P Q + T.card * (1/135)) := by
    unfold slack T weighted
    rw [sub_sub_cancel,← sum_ind_eq,sum_mul,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i hi
    have := big i hi
    have := h.gain i hi
    by_cases mark : i ∈ C ∧ (P i).card = 2
    · rw [ind_true mark,coeff,if_pos mark.1,(h.small i hi mark.1).2.1,mark.2]
      norm_num [mass,cost,Nat.choose]
    rw [ind_false mark,zero_mul,add_zero,← ratio_mul_cost,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (cost_pos _ _).le
    rw [coeff]
    by_cases ci : i ∈ C
    · rw [if_pos ci]
      have ne : (P i).card ≠ 2 := fun e => mark ⟨ci,e⟩
      linarith [ratio_seven (show 7 ≤ (P i).card + (Q i).card by omega)]
    · rw [if_neg ci,one_mul]
      exact (ratio_one (by omega)).trans (by norm_num)
  linarith only [slack_bound,bound]

end
end Research.Modulus.SignedRows
