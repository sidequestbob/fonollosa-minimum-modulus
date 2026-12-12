import FormalLayers.ExchangeColumns

/-! E2 and the rank bookkeeping. A nonnegative match tag contributes a
singleton at precisely that tag. Higher masses sum over the allowed ranks. -/
namespace FormalLayers
open Finset
noncomputable section
variable {n : ℕ} (x : Var → ℝ) (w : Row → ℝ)

def pairRank (w : Row → ℝ) (m : ℤ) := gate (0 ≤ m) * (w (.rank m.toNat 1)/4)

def massRank (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (m j : ℤ) :=
  ∑ tr ∈ higherRanks n m j, w (.rank tr.1 tr.2) * x (.mass m j tr.1 tr.2)

lemma higherRanks_iff {m j : ℤ} {tr : ℕ × ℕ} :
    tr ∈ higherRanks n m j ↔ tr ∈ (ranks n).toFinset ∧ massAllowed m j tr.1 tr.2 := by
  simp only [higherRanks,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]

lemma rank_split (he : ExchangeProfile n x) (tr : ℕ × ℕ) (h : tr ∈ (ranks n).toFinset) :
    x (.exchange tr.1 tr.2) =
      (∑ c ∈ classes.toFinset, if c.1 = (tr.1:ℤ) ∧ tr.2 = 1 then frac x c.1 c.2/4 else 0) +
      (∑ c ∈ higherClasses.toFinset, if tr ∈ higherRanks n c.1 c.2 then
        x (.mass c.1 c.2 tr.1 tr.2) else 0) := by
  rw [he.rank _ _ (List.mem_toFinset.mp h),rankValue]
  by_cases hr : tr.2 = 1
  · have hh (m j : ℤ) : tr ∉ higherRanks n m j := by
      intro hx
      have hk := (higherRanks_iff.mp hx).2.1
      omega
    simp only [hh,if_false,sum_const_zero,add_zero,hr,if_true,and_true]
  · simp only [hr,if_false,and_false,sum_const_zero,zero_add]

lemma pairRank_eq (hn : 6 ≤ n) (m j : ℤ) (hc : (m,j) ∈ classes.toFinset) :
    (∑ tr ∈ (ranks n).toFinset, w (.rank tr.1 tr.2) *
      (if m=(tr.1:ℤ) ∧ tr.2=1 then frac x m j/4 else 0)) = frac x m j * pairRank w m := by
  have hm : m ≤ 2 := by
    exact (show ∀ c ∈ classes.toFinset, c.1 ≤ 2 from by decide) _ hc
  by_cases h : 0 ≤ m
  · have hk : (m.toNat,1) ∈ (ranks n).toFinset := ranks_iff.mpr (by omega)
    rw [sum_eq_single_of_mem _ hk]
    · simp only [pairRank,gate_yes h,Int.toNat_of_nonneg h,true_and,if_true]
      ring
    · intro tr _ hne
      have he : ¬(m=(tr.1:ℤ) ∧ tr.2=1) := by
        intro e
        exact hne (Prod.ext (by dsimp only; omega) e.2)
      rw [if_neg he,mul_zero]
  · rw [pairRank,gate_no h,zero_mul,mul_zero]
    refine sum_eq_zero fun tr _ => ?_
    rw [if_neg (by omega : ¬(m=(tr.1:ℤ) ∧ tr.2=1)),mul_zero]

lemma massRank_eq (n : ℕ) (m j : ℤ) :
    (∑ tr ∈ (ranks n).toFinset, w (.rank tr.1 tr.2) *
      (if tr ∈ higherRanks n m j then x (.mass m j tr.1 tr.2) else 0)) =
      massRank n x w m j := by
  have he : (ranks n).toFinset.filter (· ∈ higherRanks n m j) = higherRanks n m j := by
    ext tr
    rw [mem_filter,higherRanks_iff]
    tauto
  simp only [mul_ite,mul_zero,← sum_filter,he,massRank]

lemma rankReceipt_eq (hn : 6 ≤ n) (he : ExchangeProfile n x) :
    rankReceipt n x w =
      (∑ c ∈ classes.toFinset, frac x c.1 c.2 * pairRank w c.1) +
      (∑ c ∈ higherClasses.toFinset, massRank n x w c.1 c.2) := by
  calc
    _ = ∑ tr ∈ (ranks n).toFinset, w (.rank tr.1 tr.2) * (
      (∑ c ∈ classes.toFinset, if c.1 = (tr.1:ℤ) ∧ tr.2 = 1 then frac x c.1 c.2/4 else 0) +
      (∑ c ∈ higherClasses.toFinset, if tr ∈ higherRanks n c.1 c.2 then
        x (.mass c.1 c.2 tr.1 tr.2) else 0)) :=
      sum_congr rfl fun tr h => by rw [rank_split x he tr h]
    _ = _ := by
      simp only [mul_add,mul_sum,sum_add_distrib]
      rw [sum_comm (t:=classes.toFinset),sum_comm (t:=higherClasses.toFinset)]
      exact congrArg₂ (· + ·) (sum_congr rfl fun c hc => pairRank_eq x w hn _ _ hc)
        (sum_congr rfl fun _ _ => massRank_eq x w n _ _)

lemma higherClasses_iff {c : ℤ × ℤ} :
    c ∈ higherClasses.toFinset ↔ c ∈ classes.toFinset ∧ c.1 ≤ 0 := by
  simp only [higherClasses,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]

lemma pairCaps_eq :
    (∑ c ∈ classes.toFinset, frac x c.1 c.2 * evalCol (classLimits c.1 c.2) w) =
      ∑ c ∈ higherClasses.toFinset, frac x c.1 c.2 * evalCol (classLimits c.1 c.2) w := by
  symm
  refine sum_subset (fun c h => (higherClasses_iff.mp h).1) fun c hc h => ?_
  have h₀ : 0 < c.1 := by
    by_contra! hle
    exact h (higherClasses_iff.mpr ⟨hc,hle⟩)
  rw [classLimits,if_neg (by omega : c.1 ≠ 0),if_neg (by omega : c.1 ≠ -1),
    eval_empty,mul_zero]

end
#print axioms rankReceipt_eq
end FormalLayers
