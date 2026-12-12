import FormalLayers.LengthProfile

/-! Division by the sampling counts. The factors 2 and 4^r cancel
because fullCount enumerates both orientations of every exchange. -/
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
variable {A : Finset G} {s k i : ℕ} (x : Var → ℝ)

lemma freqZ_val (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :
    freqZ A.card (withLayers A x) s (fun a b => (f a b:ℝ)) =
      (bucketSum A s f:ℝ) / N A.card := by
  simp only [freqZ,withLayers,zValue,bucketSum,Nat.cast_sum,Nat.cast_mul,mul_div_assoc,sum_div]

lemma tailFreq_val (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) {a b : ℕ} (h : 0 < a+b) :
    tailFreq A.card (withLayers A x) s a b = (tailCount A s a b:ℝ)/N A.card := by
  have hh := freqZ_val x A s (fun i j => if a ≤ i ∧ b ≤ j then 1 else 0)
  rw [bucket_tail hv hd hs hs' h] at hh
  simpa only [tailFreq,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hh

lemma exchangeMoment_val (hn : 2 ≤ A.card) (s i : ℕ) :
    exchangeMoment A.card (withLayers A x) s i =
      (↑(∑ tr ∈ (ranks A.card).toFinset,
        fullCount A tr.1 tr.2 * restorations A.card s tr.1 tr.2 i):ℝ) / (2*N A.card) := by
  have hp : (0:ℝ) < pairs A.card := by exact_mod_cast pairs_pos hn
  have hN := N_pos A.card
  simp only [exchangeMoment,withLayers,exchangeMass,Nat.cast_sum,Nat.cast_mul,sum_div]
  refine sum_congr rfl fun tr _ => ?_
  field_simp

lemma edgeFreq_val (hk : 1 ≤ k) (hn : k < A.card) (f : ℕ → ℕ) :
    edgeFreq A.card (withLayers A x) k f = (edgeCount A k f:ℝ) / sampleSize A.card k := by
  have hp : (0:ℝ) < pairs A.card := by exact_mod_cast pairs_pos (show 2 ≤ A.card by omega)
  have hc : (0:ℝ) < (A.card-2).choose (k-1) := by
    exact_mod_cast Nat.choose_pos (show k-1 ≤ A.card-2 by omega)
  rw [sampleSize,← two_pairs]
  simp only [edgeFreq,withLayers,exchangeMass,edgeCount,Nat.cast_sum,Nat.cast_mul,
    Nat.cast_ofNat,sum_div]
  refine sum_congr rfl fun tr _ => ?_
  field_simp

lemma vValue_scaled (hn : 0 < A.card) (s i : ℕ) :
    (A.card:ℝ) * vValue A s i = (vacancyNum A s i:ℝ) / N A.card := by
  have ha : (0:ℝ) < A.card := by exact_mod_cast hn
  rw [vValue]
  field_simp

lemma uValue_unit (hm : Fintype.card G < 2^A.card) (s : ℕ) : inUnit (uValue A s) := by
  refine ⟨div_nonneg (by positivity) (N_pos _).le,(div_le_one (N_pos _)).mpr ?_⟩
  unfold N
  exact_mod_cast (card_le_univ (repeated A s)).trans hm.le

lemma zValue_unit (hm : Fintype.card G < 2^A.card) (s i j : ℕ) : inUnit (zValue A s i j) := by
  refine ⟨div_nonneg (by positivity) (N_pos _).le,(div_le_one (N_pos _)).mpr ?_⟩
  unfold N
  exact_mod_cast (card_le_univ (bucket A s i j)).trans hm.le

lemma vValue_unit (hm : Fintype.card G < 2^A.card) (hn : 0 < A.card) (s i : ℕ) :
    inUnit (vValue A s i) := by
  have hN := N_pos A.card
  have ha : (0:ℝ) < A.card := by exact_mod_cast hn
  unfold inUnit vValue
  refine ⟨by positivity,(div_le_one (mul_pos ha hN)).mpr ?_⟩
  unfold N
  exact_mod_cast (vacancy_le A s i).trans (Nat.mul_le_mul_left A.card hm.le)

omit [Fintype G] in
lemma qValue_unit (A : Finset G) (k : ℕ) : inUnit (qValue A k) := by
  unfold qValue
  split
  · rename_i h
    have hc : (0:ℝ) < sampleSize A.card k := by exact_mod_cast sample_pos h.1 h.2
    exact ⟨div_nonneg (by positivity) hc.le,(div_le_one hc).mpr (by
      exact_mod_cast unusedNum_le h.1 h.2)⟩
  · exact ⟨le_rfl,zero_le_one⟩

lemma normalized_opposite (hv : UniqueSums A) (hm : Fintype.card G < 2^A.card)
    (hs : s ≤ A.card) :
    uValue A s + uValue A (A.card-s) + ((A.card.choose s:ℝ)+1)/N A.card ≤ 1 := by
  rw [uValue,uValue,← add_div,← add_div,div_le_one (N_pos _)]
  unfold N
  exact_mod_cast (show (repeated A s).card + (repeated A (A.card-s)).card +
    (A.card.choose s + 1) ≤ 2^A.card by
      have hh := (opposite_card hv hs).trans_lt hm
      omega)

lemma normalized_middle (hv : UniqueSums A) (hm : Fintype.card G < 2^A.card)
    (hs : 2*s = A.card) (hpos : 0 < s) :
    2*uValue A s + ((A.card.choose s:ℝ)+2)/N A.card ≤ 1 := by
  rw [uValue,← mul_div_assoc,← add_div,div_le_one (N_pos _)]
  unfold N
  exact_mod_cast (show 2*(repeated A s).card + (A.card.choose s + 2) ≤ 2^A.card by
    have hh := middle_card hv hm hs hpos
    omega)

lemma normalized_support (A : Finset G) (s : ℕ) :
    freqZ A.card (withLayers A x) s (fun _ _ => 1) ≤ uValue A s := by
  have h := freqZ_val x A s (fun _ _ => 1)
  simp only [Nat.cast_one] at h
  rw [h,uValue]
  exact div_le_div_of_nonneg_right (by exact_mod_cast bucket_total A s) (N_pos _).le

lemma normalized_plain (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s) (hs' : s ≤ A.card) :
    freqZ A.card (withLayers A x) s (fun i _ => i) =
      (A.card:ℝ) * (A.card-1).choose (s-2) / N A.card := by
  rw [freqZ_val x A s (fun i _ => i),bucket_moment hv hd hs hs' _ rfl]
  have h := first_plain hv (s-2) (by omega)
  rw [Nat.sub_add_cancel hs] at h
  rw [h,Nat.cast_mul]

lemma normalized_triple (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s) (hs' : s ≤ A.card) :
    freqZ A.card (withLayers A x) s (fun _ j => j) =
      (tripleCount A.card (s-2):ℝ) / N A.card := by
  rw [freqZ_val x A s (fun _ j => j),bucket_moment hv hd hs hs' _ rfl]
  have h := first_triple hv (s-2) (by omega)
  rw [Nat.sub_add_cancel hs] at h
  rw [h]

lemma normalized_second (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (i : ℕ) :
    freqZ A.card (withLayers A x) s (fun a b => localMoment i a b) =
      exchangeMoment A.card (withLayers A x) s i := by
  rw [freqZ_val x A s (localMoment i),bucket_moment hv hd hs hs' _ (by
    simp [localMoment,pairs]),exchangeMoment_val x (hs.trans hs'),
    ← second_moments hv hd,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

end
#print axioms normalized_second
#print axioms edgeFreq_val
end FormalLayers
