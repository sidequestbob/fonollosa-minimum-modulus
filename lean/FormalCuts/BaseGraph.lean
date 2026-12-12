import FormalCuts.Prices
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Normalization of the bipartite graph inequality, including empty sides. -/
namespace FormalCuts
open Finset
noncomputable section

def cost (n l r : ℝ) : ℝ := n / (2 * (1 + max l r))

def imbalance (r s : ℝ) : ℝ := (s-r)/(r+s)

lemma weight_cost {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (l k : ℝ) :
    price (l/s) (k/r) (imbalance r s) (2/(r+s)) = cost (r+s) l k := by
  have hn : 0 < r+s := by positivity
  have hL : (1 + imbalance r s) * (l / s) = 2/(r+s)*l := by
    unfold imbalance
    field_simp
    ring
  have hR : (1 - imbalance r s) * (k / r) = 2/(r+s)*k := by
    unfold imbalance
    field_simp
    ring
  unfold price cost
  rw [hL, hR, ← mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2/(r+s)),
      ← mul_one_add, mul_inv, inv_div, div_eq_mul_inv (r+s) (2 * _), mul_inv]
  ring

variable {α β : Type*} [Fintype α] [Fintype β]

theorem finite_graph_bound (hp : G4pos) (hq : G5pos)
    (f : α → β → ℝ) (hf : ∀ a b, 0 ≤ f a b) (hf' : ∀ a b, f a b ≤ 1)
    {r s : ℝ} (er : r = Fintype.card α) (es : s = Fintype.card β)
    (hr : 0 < r) (hs : 0 < s) (hn : 100 ≤ r+s) :
    r*s*(target - weight*(imbalance r s)^2) ≤
      ∑ a, ∑ b, ((1-f a b)*cost (r+s) (∑ j, f a j) (∑ i, f i b) + mu * f a b) := by
  let L : α → ℝ := fun a => ∑ j, f a j
  let R : β → ℝ := fun b => ∑ i, f i b
  let x : α → ℝ := fun a => L a / s
  let y : β → ℝ := fun b => R b / r
  let t := (∑ a, L a)/(r*s)
  have nx (a) : 0 ≤ x a := div_nonneg (sum_nonneg fun b _ => hf a b) hs.le
  have ny (b) : 0 ≤ y b := div_nonneg (sum_nonneg fun a _ => hf a b) hr.le
  have ux (a) : x a ≤ 1 := by
    apply (div_le_one hs).mpr
    calc
      _ ≤ ∑ _ : β, (1 : ℝ) := sum_le_sum fun b _ => hf' a b
      _ = s := by simp [es]
  have uy (b) : y b ≤ 1 := by
    apply (div_le_one hr).mpr
    calc
      _ ≤ ∑ _ : α, (1 : ℝ) := sum_le_sum fun a _ => hf' a b
      _ = r := by simp [er]
  have un : -1 ≤ imbalance r s := by
    apply (le_div_iff₀ (by positivity : 0 < r+s)).mpr
    linarith
  have up : imbalance r s ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < r+s)).mpr
    linarith
  have nt : 0 ≤ t := div_nonneg
    (sum_nonneg fun a _ => sum_nonneg fun b _ => hf a b) (by positivity)
  have re (a) : (∑ b, f a b) = Fintype.card β * x a := by
    rw [← es]
    change L a = s * (L a / s)
    field_simp
  have ce (b) : (∑ a, f a b) = Fintype.card α * y b := by
    rw [← er]
    change R b = r * (R b / r)
    field_simp
  have ym : (∑ b, y b) = Fintype.card β * t := by
    simp only [y, t, ← sum_div, R, L, ← es]
    rw [sum_comm]
    field_simp
  have xm : (∑ a, x a) = Fintype.card α * t := by
    simp only [x, t, ← sum_div, ← er]
    field_simp
  have hc : 2/(r+s) ≤ 1/50 := by
    apply (div_le_iff₀ (by positivity : 0 < r+s)).mpr
    linarith
  have h := graph_of_signs hp hq f x y (imbalance r s) t (2/(r+s))
    nx ux ny uy un up nt (by positivity) hc hf hf' re ce ym xm
  have ht : r*s*t = ∑ a, ∑ b, f a b := by
    change r*s*((∑ a, L a)/(r*s)) = ∑ a, L a
    field_simp
  simp only [x, y, L, R, weight_cost hr hs, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← er, ← es, slack] at h
  simp only [sum_add_distrib, ← mul_sum]
  rw [← ht]
  linarith only [h]

theorem graph_finset_of_signs (hp : G4pos) (hq : G5pos)
    {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α → β → ℝ) (hf : ∀ a ∈ S, ∀ b ∈ T, 0 ≤ f a b)
    (hf' : ∀ a ∈ S, ∀ b ∈ T, f a b ≤ 1) (n : ℝ)
    (he : n = S.card + (T.card : ℝ)) (hn : 100 ≤ n) :
    S.card*T.card*(target - weight*(imbalance S.card T.card)^2) ≤
      ∑ a ∈ S, ∑ b ∈ T, ((1-f a b)*cost n (∑ j ∈ T, f a j) (∑ i ∈ S, f i b) + mu * f a b) := by
  subst n
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  rcases T.eq_empty_or_nonempty with h' | h'
  · simp [h']
  have hr : 0 < (S.card : ℝ) := by exact_mod_cast h.card_pos
  have hs : 0 < (T.card : ℝ) := by exact_mod_cast h'.card_pos
  have hb := finite_graph_bound hp hq (fun a : S => fun b : T => f a b)
    (fun a b => hf a a.property b b.property) (fun a b => hf' a a.property b b.property)
    (by simp) (by simp) hr hs hn
  simp only [Finset.univ_eq_attach] at hb
  refine le_trans hb (le_of_eq ?_)
  conv => rhs; rw [← Finset.sum_attach S]
  refine sum_congr rfl fun a _ => ?_
  conv => rhs; rw [← Finset.sum_attach T]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.sum_attach T (f a), Finset.sum_attach S (fun i => f i b)]

end
end FormalCuts
