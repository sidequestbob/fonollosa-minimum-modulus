import FormalLayers.Sparse

/-! The quadratic runs used for the Z columns have exactly the same
linear expressions as the individual columns at every permitted y. -/
namespace FormalLayers
open Finset
noncomputable section
variable {n s i j : ℕ} (x : Var → ℝ) (w : Row → ℝ)

def tailWeight (w : Row → ℝ) (n s i j : ℕ) :=
  gate (n=7) * gate (s=4) * (gate (3 ≤ i) * w .tail7x + gate (3 ≤ j) * w .tail7y) +
  gate (n=10) * gate (s=5) *
    (gate (4 ≤ i) * w .tail10a + gate (3 ≤ i ∧ 1 ≤ j) * w .tail10b) +
  gate (n=10) * gate (s=6) * gate (4 ≤ i) * w .tail10c +
  gate (n=12) * gate (s=6) * gate (4 ≤ i) * w .tail12

def zWeight (w : Row → ℝ) (n s i j : ℕ) :=
  w (.support s) + i * w (.plain s) + j * w (.triple s) +
  (pairs i:ℝ) * w (.moment s 0) + (i:ℝ)*j * w (.moment s 1) +
  (pairs j:ℝ) * w (.moment s 2) +
  gate (low n < s) * gate (1 ≤ i) *
    ((minUsed s i j:ℝ) - n) * w (.vacant s i) - tailWeight w n s i j

lemma eval_tails (n s i j : ℕ) : evalCol (tailTerms n s i j) w = -tailWeight w n s i j := by
  simp only [tailTerms,eval_append,eval_gate,eval_cons,eval_empty,tailWeight,gate_and,
    Int.cast_neg,Int.cast_one,Nat.cast_one,div_one,add_zero]
  ring

lemma eval_zConst (n s i j : ℕ) :
    evalCol (zConst n s i j) w =
      w (.support s) + i*w (.plain s) + (pairs i:ℝ)*w (.moment s 0) +
      gate (low n < s) * gate (1 ≤ i) * ((minUsed s i j:ℝ) - n) * w (.vacant s i) := by
  simp only [zConst,eval_append,eval_gate,eval_cons,eval_empty,minUsed,gate_and,
    Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_ite,Int.cast_one,Int.cast_zero,
    Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,div_one,add_zero]
  ring

lemma value_single (n s i j : ℕ) :
    Block.value x w (zSingle n s i j) = x (.Z s i j) * zWeight w n s i j := by
  simp only [zSingle,Block.value,eval_append,eval_zConst,eval_cons,eval_empty,eval_tails,
    Int.cast_natCast,Int.cast_mul,Nat.cast_mul,Nat.cast_one,div_one,add_zero,zWeight]
  ring

lemma pairs_real (n : ℕ) : (pairs n:ℝ) = (n:ℝ)*((n:ℝ)-1)/2 := by
  cases n with
  | zero => simp [pairs]
  | succ n =>
    have h : (2:ℝ)*(pairs (n+1):ℝ) = ((n+1:ℕ):ℝ)*(((n+1)-1:ℕ):ℝ) := by
      exact_mod_cast two_pairs (n+1)
    rw [Nat.add_sub_cancel] at h
    rw [Nat.cast_add,Nat.cast_one] at h ⊢
    linarith

lemma tailWeight_zero (h : ¬(n = 7 ∨ n = 10 ∨ n = 12)) (s i j : ℕ) :
    tailWeight w n s i j = 0 := by
  push Not at h
  simp [tailWeight,gate,h.1,h.2.1,h.2.2]

lemma const_run (n s i j y : ℕ) (h : i ≠ 1 ∨ 1 ≤ j) (hy : j ≤ y) :
    evalCol (zConst n s i j) w = evalCol (zConst n s i y) w := by
  by_cases hi : i = 0
  · simp [eval_zConst,gate,hi]
  · have hh : 2 ≤ i+j := by omega
    have hh' : 2 ≤ i+y := by omega
    simp only [zConst,if_pos hh,if_pos hh']

lemma value_run (hn : ¬(n = 7 ∨ n = 10 ∨ n = 12)) (s i start count : ℕ)
    (h : i ≠ 1 ∨ 1 ≤ start) :
    Block.value x w (zRun n s i start count) =
      ∑ j ∈ (List.range' start count).toFinset, x (.Z s i j) * zWeight w n s i j := by
  unfold zRun
  rw [Block.value,← List.sum_toFinset _ (List.nodup_range' ..)]
  refine sum_congr rfl fun j hj => ?_
  have h₁ := (List.mem_range'_1.mp (List.mem_toFinset.mp hj)).1
  rw [const_run w n s i start j h h₁]
  simp only [quad,eval_zConst,eval_cons,eval_empty,zWeight,tailWeight_zero w hn,
    Int.cast_one,Int.cast_natCast,Nat.cast_one,Nat.cast_ofNat,div_one,add_zero,sub_zero]
  rw [pairs_real j]
  ring

def ySet (n i : ℕ) :=
  (List.range' (if i=0 then 1 else 0) (n+1-i-(if i=0 then 1 else 0))).toFinset

lemma value_slice (hn : 1 ≤ n) (s i : ℕ) :
    blockVal x w (zSlice n s i) =
      ∑ j ∈ ySet n i, x (.Z s i j) * zWeight w n s i j := by
  by_cases h : n = 7 ∨ n = 10 ∨ n = 12
  · simp only [zSlice,if_pos h,block_map x w (List.nodup_range' ..),value_single,ySet]
  by_cases hi : i=1
  · subst i
    have e : ySet n 1 = insert 0 (List.range' 1 (n-1)).toFinset := by
      ext j
      simp only [ySet,show (1:ℕ) ≠ 0 by decide,if_false,mem_insert,
        List.mem_toFinset,List.mem_range'_1]
      omega
    have hz : 0 ∉ (List.range' 1 (n-1)).toFinset := by
      simp [List.mem_range'_1]
    simp only [zSlice,if_neg h,if_true,block_cons,block_nil,value_single,
      value_run x w h s 1 1 (n-1) (.inr le_rfl),e,sum_insert hz,add_zero]
  · simp only [zSlice,if_neg h,if_neg hi,block_cons,block_nil,add_zero,ySet]
    exact value_run x w h _ _ _ _ (.inl hi)

lemma xy_sum (hs : s ≠ 2) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ xySet n s, f p.1 p.2) =
      ∑ i ∈ (List.range (n-s+2)).toFinset, ∑ j ∈ ySet n i, f i j := by
  rw [xySet,sum_filter,sum_product,List.toFinset_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [mem_filter,mem_range,hs,false_implies,and_true,ySet,List.mem_toFinset,
    List.mem_range'_1]
  split_ifs <;> omega

lemma zBlocks_eq (hn : 1 ≤ n) (s : ℕ) :
    blockVal x w (zBlocks n s) =
      ∑ p ∈ xySet n s, x (.Z s p.1 p.2) * zWeight w n s p.1 p.2 := by
  by_cases hs : s=2
  · subst s
    have e : xySet n 2 = {(1,0)} := by
      ext ⟨i,j⟩
      rw [xySet_iff,mem_singleton,Prod.mk.injEq]
      omega
    rw [e,sum_singleton,zBlocks,if_pos rfl,block_cons,block_nil,add_zero,value_single]
  rw [zBlocks,if_neg hs,block_flat x w List.nodup_range,
    xy_sum hs (fun i j => x (.Z s i j) * zWeight w n s i j)]
  exact sum_congr rfl fun i _ => value_slice x w hn s i

end
#print axioms zBlocks_eq
end FormalLayers
