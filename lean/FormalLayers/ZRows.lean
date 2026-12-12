import FormalLayers.ZColumns

/-! Transposing the Z columns gives the local moment, vacancy and tail sums. -/
namespace FormalLayers
open Finset
noncomputable section
variable {n s i j : ℕ} (x : Var → ℝ) (w : Row → ℝ)

def tailPaid (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) :=
  gate (n=7) * (w .tail7x * tailFreq n x 4 3 0 + w .tail7y * tailFreq n x 4 0 3) +
  gate (n=10) * (w .tail10a * tailFreq n x 5 4 0 + w .tail10b * tailFreq n x 5 3 1) +
  gate (n=10) * (w .tail10c * tailFreq n x 6 4 0) +
  gate (n=12) * (w .tail12 * tailFreq n x 6 4 0)

def tailDue (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) :=
  gate (n=7) * (w .tail7x * (21 * x .tri / N n) + w .tail7y * (7 * x .tri / N n)) +
  gate (n=10) * (w .tail10a * (4 * H6 n x / N n) + w .tail10b * (10 * H6 n x / N n)) +
  gate (n=10) * (w .tail10c * (8 * H6 n x / N n)) +
  gate (n=12) * (w .tail12 *
    ((36 * H6 n x - 10 * (pairs n:ℝ) * singleMatch x 4) / N n))

lemma tailDue_le (hw : Admissible w) (ht : TailProfile n x) :
    tailDue n x w ≤ tailPaid n x w := by
  unfold tailDue tailPaid
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · rw [gate_mul,gate_mul]
    split
    · rename_i h
      exact add_le_add (mul_le_mul_of_nonneg_left (ht.tail7x h) (hw _ rfl))
        (mul_le_mul_of_nonneg_left (ht.tail7y h) (hw _ rfl))
    · exact le_rfl
  · rw [gate_mul,gate_mul]
    split
    · rename_i h
      exact add_le_add (mul_le_mul_of_nonneg_left (ht.tail10a h) (hw _ rfl))
        (mul_le_mul_of_nonneg_left (ht.tail10b h) (hw _ rfl))
    · exact le_rfl
  · rw [gate_mul,gate_mul]
    split
    · exact mul_le_mul_of_nonneg_left (ht.tail10c (by assumption)) (hw _ rfl)
    · exact le_rfl
  · rw [gate_mul,gate_mul]
    split
    · exact mul_le_mul_of_nonneg_left (ht.tail12 (by assumption)) (hw _ rfl)
    · exact le_rfl

def tailPay (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (s : ℕ) :=
  gate (n=7) * (gate (s=4) * (w .tail7x * tailFreq n x s 3 0 +
    w .tail7y * tailFreq n x s 0 3)) +
  gate (n=10) * (gate (s=5) * (w .tail10a * tailFreq n x s 4 0 +
    w .tail10b * tailFreq n x s 3 1)) +
  gate (n=10) * (gate (s=6) * (w .tail10c * tailFreq n x s 4 0)) +
  gate (n=12) * (gate (s=6) * (w .tail12 * tailFreq n x s 4 0))

lemma sum_gate {α : Type*} [DecidableEq α] (S : Finset α) (a : α) (f : α → ℝ) :
    (∑ i ∈ S, gate (i=a) * f i) = gate (a∈S) * f a := by
  simp only [gate_mul,sum_ite_eq']

lemma tailPay_sum (n : ℕ) :
    (∑ s ∈ lengthSet n, tailPay n x w s) = tailPaid n x w := by
  simp only [tailPay,tailPaid,sum_add_distrib,← mul_sum,sum_gate]
  have h₇ : 4 ∈ lengthSet 7 := by decide
  have h₁₀ : 5 ∈ lengthSet 10 := by decide
  have h₁₀' : 6 ∈ lengthSet 10 := by decide
  have h₁₂ : 6 ∈ lengthSet 12 := by decide
  by_cases hn : n=7
  · subst n
    simp [gate,h₇]
  by_cases hn' : n=10
  · subst n
    simp [gate,h₁₀,h₁₀']
  by_cases hn'' : n=12
  · subst n
    simp [gate,h₁₂]
  simp [gate,hn,hn',hn'']

lemma tailPay_eq (n s : ℕ) :
    tailPay n x w s = ∑ p ∈ xySet n s, x (.Z s p.1 p.2) * tailWeight w n s p.1 p.2 := by
  simp only [tailPay,tailFreq,freqZ,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [Nat.zero_le,and_true,true_and,tailWeight,← gate_mul]
  ring

lemma vacCost_sum (n s : ℕ) :
    (∑ i ∈ xSet n s, w (.vacant s i) * vacCost n x s i) =
      ∑ p ∈ xySet n s, gate (1 ≤ p.1) * ((minUsed s p.1 p.2:ℝ) - n) *
        w (.vacant s p.1) * x (.Z s p.1 p.2) := by
  simp only [vacCost,freqZ,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have hi := (xySet_iff.mp hp).1
  by_cases h : 1 ≤ p.1
  · have hm := xSet_iff.mpr ⟨h,hi⟩
    rw [sum_eq_single_of_mem p.1 hm,gate_yes h,if_pos rfl]
    · ring
    · intro i _ hne
      simp [Ne.symm hne]
  · rw [gate_no h,zero_mul,zero_mul,zero_mul]
    refine sum_eq_zero fun i hi' => ?_
    have hne : p.1 ≠ i := by have := (xSet_iff.mp hi').1; omega
    simp [hne]

def zIncome (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (s : ℕ) :=
  w (.support s) * freqZ n x s (fun _ _ => 1) +
  w (.plain s) * freqZ n x s (fun i _ => i) +
  w (.triple s) * freqZ n x s (fun _ j => j) +
  (∑ i ∈ ({0,1,2}:Finset ℕ), w (.moment s i) * freqZ n x s (fun a b => localMoment i a b)) +
  gate (low n < s) * (∑ i ∈ xSet n s, w (.vacant s i) * vacCost n x s i)

lemma zIncome_eq (hn : 1 ≤ n) (s : ℕ) :
    blockVal x w (zBlocks n s) = zIncome n x w s - tailPay n x w s := by
  rw [zBlocks_eq x w hn,zIncome,tailPay_eq,vacCost_sum]
  simp only [sum_insert (by decide : (0:ℕ) ∉ ({1,2}:Finset ℕ)),
    sum_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)),sum_singleton,freqZ,
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [localMoment,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 1 by decide,if_true,if_false,zWeight,Nat.cast_mul]
  ring

end
#print axioms zIncome_eq
end FormalLayers
