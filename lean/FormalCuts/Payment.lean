import FormalCuts.Edges
import FormalCuts.Charge

namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

lemma cost_le_max (n l r : ℕ) {x y : ℝ} (h : 0 ≤ x) (g : 0 ≤ y)
    (or' : ((l : ℝ) + 1)⁻¹ ≤ x ∨ ((r : ℝ) + 1)⁻¹ ≤ y) :
    cost n l r ≤ (n:ℝ) / 2 * (x+y) := by
  apply le_trans (b := (n:ℝ) / 2 * (1 + max (l:ℝ) (r:ℝ))⁻¹)
  · unfold cost
    simp only [div_eq_mul_inv, mul_inv_rev]
    exact le_of_eq (by ring)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases or' with hl | hr
  · have hh : (l:ℝ) + 1 ≤ 1 + max (l:ℝ) (r:ℝ) := by
      linarith [le_max_left (l:ℝ) (r:ℝ)]
    exact (inv_anti₀ (by positivity) hh).trans (hl.trans (le_add_of_nonneg_right g))
  · have hh : (r:ℝ) + 1 ≤ 1 + max (l:ℝ) (r:ℝ) := by
      linarith [le_max_right (l:ℝ) (r:ℝ)]
    exact (inv_anti₀ (by positivity) hh).trans (hr.trans (le_add_of_nonneg_left h))

lemma cost_pointwise (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S) :
    nonedgeCost A (edge A) S b a ≤ A.card / (2:ℝ) *
      (charge A a (stamp S b) + charge A b (stamp (A\S) a)) := by
  unfold nonedgeCost
  split_ifs with h
  · exact mul_nonneg (by positivity) (add_nonneg (charge_nonneg ..) (charge_nonneg ..))
  apply cost_le_max _ _ _ (charge_nonneg ..) (charge_nonneg ..)
  by_cases hu : Used A a (stamp S b)
  · right
    have hu' : ¬ Used A b (stamp (A\S) a) := fun hu' => h (edge_of_used hv hs hb ha hu hu')
    simp [charge, hu',right_pivot_count hv hs ha]
  · left
    simp [charge,hu,left_pivot_count hv hs hb]

omit [AddCommGroup G] in
lemma sumCuts_complement (A : Finset G) (f : Finset G → G → G → ℝ) :
    sumCuts A (fun S b a => f (A\S) a b) = sumCuts A f := by
  unfold sumCuts
  refine sum_bij' (fun S _ => A\S) (fun S _ => A\S)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs))
    (fun _ hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs)) ?_
  intro S hs
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs), sum_comm]

lemma one_side [Fintype G] (hv : UniqueSums A) :
    sumCuts A (fun S b a => charge A a (stamp S b)) ≤
      A.card * ((Fintype.card G:ℝ) - 2^(A.card-1)) := by
  calc
    _ ≤ ∑ S ∈ A.powerset, ∑ b ∈ S, ∑ a ∈ A, charge A a (stamp S b) := by
      refine sum_le_sum fun S _ => sum_le_sum fun b _ => ?_
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => charge_nonneg ..
    _ = ∑ a ∈ A, ∑ S ∈ A.powerset, ∑ b ∈ S, charge A a (stamp S b) := by
      rw [sum_comm (s:=A)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _a ∈ A, ((Fintype.card G:ℝ) - 2^(A.card-1)) := by
      refine sum_le_sum fun a ha => ?_
      rw [charge_count hv,le_sub_iff_add_le,add_comm]
      exact_mod_cast capacity hv ha
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/-- G2 in its unnormalized form. No doubling or cyclicity hypothesis. -/
theorem cut_cost [Fintype G] (hv : UniqueSums A) :
    sumCuts A (nonedgeCost A (edge A)) ≤
      (A.card:ℝ)^2 * ((Fintype.card G:ℝ) - 2^(A.card-1)) := by
  let f : Finset G → G → G → ℝ := fun S b a => charge A a (stamp S b)
  calc
    _ ≤ sumCuts A (fun S b a => A.card / (2:ℝ) * (f S b a + f (A\S) a b)) := by
      exact sum_le_sum fun _ hs => sum_le_sum fun _ hb => sum_le_sum fun _ ha =>
        cost_pointwise hv (mem_powerset.mp hs) hb ha
    _ = A.card * sumCuts A f := by
      rw [sumCuts_mul, sumCuts_add, sumCuts_complement A f]; ring
    _ ≤ _ := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (one_side hv) (by positivity)

theorem cut_density [Fintype G] (hv : UniqueSums A)
    (hn : 100 ≤ A.card) (hM : Fintype.card G ≤ 2^A.card) :
    67/256 * total A < incidences A (edge A) := by
  apply many_edges A (edge A) hn
  apply (cut_cost hv).trans
  have hn' : 2^A.card = 2^(A.card-1) * (2:ℝ) := by
    conv => lhs; rw [show A.card = A.card - 1 + 1 by omega, pow_succ]
  have hM' : (Fintype.card G:ℝ) ≤ 2^A.card := by exact_mod_cast hM
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

theorem cyclic_cut_density {M : ℕ} [NeZero M] {B : Finset (ZMod M)}
    (hv : Research.Modulus.Valid B) (hn : 100 ≤ B.card) (hM : M ≤ 2^B.card) :
    67/256 * total B < incidences B (edge B) :=
  cut_density (unique_of_valid hv) hn (by rwa [ZMod.card])

end
#print axioms cut_cost
#print axioms cyclic_cut_density
end FormalCuts
