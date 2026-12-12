import FormalCuts.Graph
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! The second and fourth moments of cut imbalance, in counting measure. -/
namespace FormalCuts
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]

def diff (A S : Finset α) : ℝ := (A.card : ℝ) - 2*S.card

theorem flip (A : Finset α) (a : α) (ha : a ∉ A) (f : ℝ → ℝ) :
    ∑ S ∈ (insert a A).powerset, f (diff (insert a A) S) =
      ∑ S ∈ A.powerset, (f (diff A S + 1)+f (diff A S - 1)) := by
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have h := notMem_of_mem_powerset_of_notMem hS ha
  simp only [diff, card_insert_of_notMem h, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
  congr 2 <;> ring

theorem moment2 (A : Finset α) :
    ∑ S ∈ A.powerset, (diff A S)^2 = A.card * (2 : ℝ)^A.card := by
  induction A using Finset.induction_on with
  | empty => simp [diff]
  | @insert a A ha ih =>
    rw [flip A a ha (fun z => z^2)]
    calc
      _ = ∑ S ∈ A.powerset, (2*(diff A S)^2 + 2) := by
        exact sum_congr rfl fun S _ => by ring
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ih, sum_const, nsmul_eq_mul, card_powerset,
          card_insert_of_notMem ha, pow_succ]
        push_cast
        ring

theorem moment4 (A : Finset α) :
    ∑ S ∈ A.powerset, (diff A S)^4 =
    (3*(A.card : ℝ)^2-2*A.card) * (2:ℝ)^A.card := by
  induction A using Finset.induction_on with
  | empty => simp [diff]
  | @insert a A ha ih =>
    rw [flip A a ha (fun z => z^4)]
    calc
      _ = ∑ S ∈ A.powerset, (2*(diff A S)^4 + 12*(diff A S)^2 + 2) := by
        exact sum_congr rfl fun S _ => by ring
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, ih, moment2, sum_const, nsmul_eq_mul,
          card_powerset, card_insert_of_notMem ha]
        rw [pow_succ (2:ℝ) A.card]
        push_cast
        ring

def total (A : Finset α) : ℝ :=
  A.card*((A.card : ℝ)-1) * (2:ℝ)^A.card/4

lemma totals (A : Finset α) (a b : ℝ) :
    ∑ S ∈ A.powerset, S.card*((A\S).card : ℝ)*(a-b*(diff A S)^2) =
       total A*(a-b*(A.card-2 : ℝ)) := by
  calc
    _ = ∑ S ∈ A.powerset, (a*A.card^2/4 -
            ((a+b*A.card^2)/4)*(diff A S)^2 + (b/4)*(diff A S)^4) := by
      refine sum_congr rfl fun S hS => ?_
      have h := mem_powerset.mp hS
      rw [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
      unfold diff
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        moment2, moment4, sum_const, nsmul_eq_mul, card_powerset]
      unfold total
      push_cast
      ring

lemma complement_card (A S : Finset α) (h : S ∈ A.powerset) :
    (↑(A\S).card : ℝ) = A.card - (S.card : ℝ) := by
  have hh := mem_powerset.mp h
  rw [card_sdiff_of_subset hh, Nat.cast_sub (card_le_card hh)]

def cutTarget (A : Finset α) : ℝ :=
  target - weight*((A.card:ℝ)-2)/(A.card:ℝ)^2

theorem sum_cut_target (A : Finset α) :
    ∑ S ∈ A.powerset, S.card*((A\S).card : ℝ)*
        (target - weight*(((↑(A\S).card : ℝ)-S.card)/(A.card:ℝ))^2) =
    total A * cutTarget A := by
  calc
    _ = ∑ S ∈ A.powerset, S.card*((A\S).card : ℝ)*
        (target - (weight/(A.card:ℝ)^2)*(diff A S)^2) := by
      refine sum_congr rfl fun S hS => ?_
      rw [complement_card A S hS]
      unfold diff
      rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [totals]
      unfold cutTarget
      ring

end
end FormalCuts
