import FormalLayers.Reindex

/-! Gathering all contributions of the U and q variables. The factors two
at central indices are exactly those produced by the reflection sums. -/
namespace FormalLayers
open Finset
noncomputable section
variable {n : ℕ} (x : Var → ℝ) (w : Row → ℝ)

def uIncome (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (s : ℕ) :=
  -(w (.support s) * x (.U s)) +
  gate (s ≤ n-s ∧ n-s ≤ high n) * (w (.opposite s) * (x (.U s) + x (.U (n-s)))) +
  gate (2*s=n) * (w .middle * (2*x (.U s))) -
  gate (low n < s) * (w (.growth s) * x (.U s)) +
  gate (low n < s) * (w (.growth s) * x (.U (s-1)))

def qIncome (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (k : ℕ) :=
  -(gate (2*k ≤ n) * (w (.complement k) * (x (.q k) + x (.q (n-k))))) +
  gate (low n < k) * (w (.deletion k) * (((k-1:ℕ):ℝ)*x (.q k))) -
  gate (low n < k) * (w (.deletion k) * (((k-1:ℕ):ℝ)*x (.q (k-1))))

def usesTerm (x : Var → ℝ) (w : Row → ℝ) (n s : ℕ) :=
  w (.uses s) * (useScale n s * x (.q (s-1)))

lemma u_value (n s : ℕ) :
    x (.U s) * evalCol (uTerms n s) w =
      -(w (.support s) * x (.U s)) +
      gate (low n ≤ n-s ∧ n-s ≤ high n) *
        ((if 2*s=n then 2 else 1) * w (.opposite (min s (n-s))) * x (.U s)) +
      gate (2*s=n) * (w .middle * (2*x (.U s))) -
      gate (low n < s) * (w (.growth s) * x (.U s)) +
      gate (s < high n) * (w (.growth (s+1)) * x (.U s)) := by
  simp only [uTerms,eval_append,eval_gate,eval_cons,eval_empty,Int.cast_ite,
    Int.cast_neg,Int.cast_one,Int.cast_ofNat,Nat.cast_one,div_one,add_zero]
  ring

lemma uTerms_sum (hn : 6 ≤ n) :
    (∑ s ∈ lengthSet n, x (.U s) * evalCol (uTerms n s) w) =
      ∑ s ∈ lengthSet n, uIncome n x w s := by
  simp only [u_value,uIncome,sum_add_distrib,sum_sub_distrib]
  rw [opp_sum hn (fun i => w (.opposite i)) (fun s => x (.U s))]
  exact congrArg (_ + ·) (by
    simpa only [Nat.add_sub_cancel] using
      growth_shift n (fun i => w (.growth i) * x (.U (i-1))))

lemma q_value (n k : ℕ) :
    x (.q k) * evalCol (qTerms n k) w =
      -((if 2*k=n then 2 else 1) * w (.complement (min k (n-k))) * x (.q k)) +
      gate (low n < k) * (w (.deletion k) * (((k-1:ℕ):ℝ)*x (.q k))) -
      gate (k < n-low n) * (w (.deletion (k+1)) * ((k:ℝ)*x (.q k))) -
      gate (k < high n) * usesTerm x w n (k+1) := by
  simp only [qTerms,eval_append,eval_gate,eval_cons,eval_empty,Int.cast_ite,usesTerm,
    useScale,binom_eq_choose,show k+1-2=k-1 by omega,Nat.add_sub_cancel,N,
    Int.cast_neg,Int.cast_one,Int.cast_ofNat,Int.cast_natCast,Int.cast_mul,
    Nat.cast_mul,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,div_one,add_zero]
  split <;> ring

lemma qTerms_sum (hn : 6 ≤ n) :
    blockVal x w ((cuts n).map fun k => .scalar (.q k) (qTerms n k)) =
      (∑ k ∈ cutSet n, qIncome n x w k) -
      (∑ s ∈ lengthSet n, gate (low n < s) * usesTerm x w n s) := by
  rw [block_map x w (cuts_nodup n)]
  simp only [Block.value,q_value,qIncome,sum_add_distrib,sum_sub_distrib,sum_neg_distrib]
  rw [comp_sum hn (fun i => w (.complement i)) (fun k => x (.q k)),
    uses_shift hn (usesTerm x w n)]
  have he := deletion_shift n
    (fun k => w (.deletion k) * (((k-1:ℕ):ℝ)*x (.q (k-1))))
  simp only [Nat.add_sub_cancel] at he
  rw [he]

end
#print axioms uTerms_sum
#print axioms qTerms_sum
end FormalLayers
