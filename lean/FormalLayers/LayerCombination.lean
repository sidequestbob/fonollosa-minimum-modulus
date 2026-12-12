import FormalLayers.LocalRows

/-! A single algebraic identity assembles all length rows and isolates
the remaining §6 contribution of the sparse profile. -/
namespace FormalLayers
open Finset
noncomputable section
variable {n : ℕ} (x : Var → ℝ) (w : Row → ℝ)

def profileIncome (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) :=
  evalCol (profileConstant n) w + blockVal x w (profileBlocks n)

lemma constants_eq (n : ℕ) :
    evalCol (constants n) w =
      evalCol (profileConstant n) w +
      (∑ s ∈ lengthSet n, evalCol (layerConstant n s) w) +
      (∑ k ∈ cutSet n, gate (2*k ≤ n)*w (.complement k)) := by
  rw [constants,eval_append,eval_append,eval_flat w (lengths_nodup n)]
  refine congrArg (fun z : ℝ => evalCol (profileConstant n) w +
    (∑ s ∈ lengthSet n, evalCol (layerConstant n s) w) + z) ?_
  have h : ((cuts n).filter (fun k => decide (2*k ≤ n))).toFinset = cutHalf n := by
    ext k
    simp [cutHalf,cutSet]
  simp only [gate_mul,← sum_filter]
  change _ = ∑ k ∈ cutHalf n, w (.complement k)
  rw [← h,List.sum_toFinset _ ((cuts_nodup n).filter _)]
  simp [evalCol,List.map_map,Function.comp_def,e]

lemma layerBlocks_sum (hn : 6 ≤ n) :
    blockVal x w ((lengths n).flatMap (layerBlocks n)) =
      (∑ s ∈ lengthSet n, uIncome n x w s) +
      ((∑ s ∈ lengthSet n, vacancyIncome n x w s) +
        ((∑ s ∈ lengthSet n, zIncome n x w s) - tailPaid n x w)) := by
  rw [block_flat x w (lengths_nodup n)]
  simp only [layerBlocks,block_cons,Block.value,block_append,vacancy_eq,
    zIncome_eq x w (show 1 ≤ n by omega),sum_add_distrib,sum_sub_distrib,
    tailPay_sum,uTerms_sum x w hn]

lemma matrix_eq (hn : 6 ≤ n) :
    (matrix n).eval x w = profileIncome n x w - rankReceipt n x w -
      tailPaid n x w + (∑ s ∈ lengthSet n, layerIncome n x w s) +
      (∑ k ∈ cutSet n, cutIncome n x w k) := by
  change evalCol (constants n) w + blockVal x w
    (profileBlocks n ++ exchangeBlocks n ++ (lengths n).flatMap (layerBlocks n) ++
      (cuts n).map fun k => .scalar (.q k) (qTerms n k)) = _
  rw [constants_eq,block_append,block_append,block_append,
    exchangeBlocks_eq,layerBlocks_sum x w hn,qTerms_sum x w hn]
  simp only [profileIncome,layerIncome,cutIncome,sum_add_distrib,sum_sub_distrib]
  ring

lemma feasible_of_profile_bound (hn : 6 ≤ n) (he : ExchangeProfile n x)
    (hl : LengthProfile n x) (ht : TailProfile n x)
    (h : ∀ w, Admissible w → profileIncome n x w ≤ rankReceipt n x w + tailDue n x w) :
    Profile n x := by
  refine of_admissible (bounded_profiles he hl) fun w hw => ?_
  rw [matrix_eq x w hn]
  refine add_nonpos (add_nonpos ?_ (sum_nonpos fun _ hs => layerIncome_le x w hw hl hs))
    (sum_nonpos fun _ hk => cutIncome_le x w hw hl hk)
  exact sub_nonpos.mpr ((sub_le_iff_le_add'.mpr (h w hw)).trans (tailDue_le x w hw ht))

end
#print axioms feasible_of_profile_bound
end FormalLayers
