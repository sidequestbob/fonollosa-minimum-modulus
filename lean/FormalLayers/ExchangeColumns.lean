import FormalLayers.Sparse

/-! Total exchange variables couple the class profile to all three L2
moments and both cut bounds. -/
namespace FormalLayers
open Finset
noncomputable section
variable (x : Var → ℝ) (w : Row → ℝ)

def rankReceipt (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) :=
  ∑ tr ∈ (ranks n).toFinset, w (.rank tr.1 tr.2) * x (.exchange tr.1 tr.2)

def secondDue (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (s : ℕ) :=
  ∑ i ∈ ({0,1,2}:Finset ℕ), w (.moment s i) * exchangeMoment n x s i

def edgeDue (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (k : ℕ) :=
  gate (low n < k) * (w (.deletion k) * edgeFreq n x k id) -
  gate (2*k ≤ n) * (w (.complement k) * edgeFreq n x k (fun _ => 1))

def momentCoeff (n s t r i : ℕ) : ℝ :=
  (pairs n:ℝ) * 4^r * (restorations n s t r i:ℝ) / N n

def edgeCoeff (n k t r : ℕ) (f : ℕ → ℕ) : ℝ :=
  (f r:ℝ) * 4^r * (edgeChoices n k t r:ℝ) / ((n-2).choose (k-1):ℝ)

def momentWeight (w : Row → ℝ) (n s t r : ℕ) :=
  ∑ i ∈ ({0,1,2}:Finset ℕ), w (.moment s i) * momentCoeff n s t r i

def edgeWeight (w : Row → ℝ) (n k t r : ℕ) :=
  gate (low n < k) * (w (.deletion k) * edgeCoeff n k t r id) -
  gate (2*k ≤ n) * (w (.complement k) * edgeCoeff n k t r (fun _ => 1))

lemma eval_momentTerms (n t r s : ℕ) :
    evalCol (momentTerms n t r s) w = - momentWeight w n s t r := by
  simp only [momentTerms,List.filterMap_cons,List.filterMap_nil,momentWeight,
    sum_insert (by decide : (0:ℕ) ∉ ({1,2}:Finset ℕ)),
    sum_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)),sum_singleton,momentCoeff]
  split_ifs <;>
    simp_all only [eval_cons,eval_empty,Int.cast_neg,Int.cast_natCast,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_zero,
      mul_zero,zero_div,add_zero,zero_add,N,neg_div] <;> ring

lemma eval_edgeTerms (n t r k : ℕ) :
    gate (t=0) * evalCol (edgeTerms n r k) w = edgeWeight w n k t r := by
  by_cases ht : t=0
  · subst t
    by_cases h : r+1 ≤ k ∧ k+r+1 ≤ n
    · simp only [edgeTerms,if_pos h,edgeWeight,edgeCoeff,edgeChoices,true_and,eval_append,
        eval_gate,eval_cons,eval_empty,id_eq,binom_eq_choose,gate_yes True.intro,
        Int.cast_neg,Int.cast_natCast,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,
        Nat.cast_ofNat,Nat.cast_mul,Nat.cast_one,add_zero]
      ring
    · simp only [edgeTerms,if_neg h,edgeWeight,edgeCoeff,edgeChoices,true_and,eval_empty,
        Nat.cast_zero,mul_zero,zero_div,sub_zero]
  · rw [gate_no ht,zero_mul]
    simp [edgeWeight,edgeCoeff,edgeChoices,ht]

lemma eval_exchangeTerms (n t r : ℕ) :
    evalCol (exchangeTerms n t r) w =
      - w (.rank t r) - (∑ s ∈ lengthSet n, momentWeight w n s t r) +
      (∑ k ∈ cutSet n, edgeWeight w n k t r) := by
  simp only [exchangeTerms,eval_append,eval_cons,eval_empty,
    eval_flat w (lengths_nodup n),eval_gate,eval_flat w (cuts_nodup n),mul_sum,
    eval_edgeTerms,eval_momentTerms,sum_neg_distrib,Int.cast_neg,Int.cast_one,
    Nat.cast_one,div_one,neg_mul,one_mul,add_zero,sub_eq_add_neg,cutSet,lengthSet]

lemma moment_transpose (n s : ℕ) :
    (∑ tr ∈ (ranks n).toFinset, x (.exchange tr.1 tr.2) * momentWeight w n s tr.1 tr.2) =
      secondDue n x w s := by
  simp only [momentWeight,mul_sum,secondDue,exchangeMoment,momentCoeff]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma edge_transpose (n k : ℕ) :
    (∑ tr ∈ (ranks n).toFinset, x (.exchange tr.1 tr.2) * edgeWeight w n k tr.1 tr.2) =
      edgeDue n x w k := by
  simp only [edgeWeight,edgeDue,edgeFreq,edgeCoeff,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma exchangeBlocks_eq (n : ℕ) :
    blockVal x w (exchangeBlocks n) =
      - rankReceipt n x w - (∑ s ∈ lengthSet n, secondDue n x w s) +
        (∑ k ∈ cutSet n, edgeDue n x w k) := by
  rw [exchangeBlocks,block_map x w (ranks_nodup n)]
  simp only [Block.value,eval_exchangeTerms,mul_add,mul_sub,mul_neg,sum_add_distrib,
    sum_sub_distrib,sum_neg_distrib,mul_sum]
  rw [sum_comm (t:=lengthSet n),sum_comm (t:=cutSet n)]
  simp only [moment_transpose,edge_transpose,rankReceipt]
  congr 3
  exact sum_congr rfl fun _ _ => mul_comm _ _

end
#print axioms exchangeBlocks_eq
end FormalLayers
