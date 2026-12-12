import FormalReduction.ShortBounds
import FormalReduction.PriceCheck

/-!
Applying the arithmetic tests to sets of at most three senders.
-/

namespace Research.Modulus
open Finset

/-- A common counting cap on weighted reciprocals. The number n
may exceed the actual size of the family. -/
theorem reciprocal_cap {I : Type*} (D : Finset I) (w p : I → ℕ) {n C : ℕ}
    (size : D.card ≤ n) (pos : ∀ i ∈ D, 0 < p i)
    (bound : ∀ i ∈ D, n * w i ≤ C * p i) :
    (∑ i ∈ D, (w i : ℚ) / p i) ≤ (C : ℚ) := by
  by_cases zero : n = 0
  · have eq : D = ∅ := card_eq_zero.mp (by omega)
    simp [eq]
  have hn : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero zero
  have item (i : I) (hi : i ∈ D) : (w i : ℚ) / p i ≤ C / (n : ℚ) := by
    have hp : (0 : ℚ) < p i := by exact_mod_cast pos i hi
    apply (div_le_div_iff₀ hp hn).mpr
    rw [mul_comm (w i : ℚ)]
    exact_mod_cast bound i hi
  refine (sum_le_card_nsmul D _ _ item).trans ?_
  rw [nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hn,mul_comm (C : ℚ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)

namespace Path
open Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S T U : Cube E}

def Eligible (f : Cube E → Cube E) (r : Cube E → Step) (R S : Cube E) : Prop :=
  r S ∈ primary ∧ R ∈ receivers f S

theorem Moves.fits (m : Moves A E g f r) (R : Cube E) : Fits (r R) :=
  (finite_prices (m.feasible R)).1

theorem Moves.allowed (m : Moves A E g f r) (h : Eligible f r R S) : ¬ Test (r S) (r R) := by
  obtain ⟨_,send⟩ := sends_iff.mp h.2
  exact m.receiver send

theorem Moves.one_fee (m : Moves A E g f r) (hs : Eligible f r R S) :
    fee (r S) (p f S) ≤ budget (r R) 1 := by
  obtain ⟨_,h⟩ := sends_iff.mp hs.2
  exact (fee_le_weight h.pos).trans (((m.fits R).2 _ hs.1 (m.allowed hs)).1)

theorem Moves.two_fees (m : Moves A E g f r) (inj : DoubleInj A)
    (hs : Eligible f r R S) (ht : Eligible f r R T)
    (ne : S ≠ T) (larger : p f T ≤ p f S) :
    fee (r S) (p f S) + fee (r T) (p f T) ≤ budget (r R) 2 := by
  obtain ⟨_,h⟩ := sends_iff.mp hs.2
  obtain ⟨_,h'⟩ := sends_iff.mp ht.2
  have bill := (((m.fits R).2 _ hs.1 (m.allowed hs)).2.2 _ ht.1 (m.allowed ht)).1
  apply le_trans _ bill
  apply add_le_add
  · exact fee_anti (denTwo_pos ..) (m.denTwo_bound inj h h' ne true (fun _ => larger))
  · exact fee_anti (denTwo_pos ..) (m.denTwo_bound inj h' h ne.symm false (by simp))

theorem Moves.three_fees (m : Moves A E g f r) (inj : DoubleInj A)
    (hs : Eligible f r R S) (ht : Eligible f r R T) (hu : Eligible f r R U)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U) (larger : p f T ≤ p f S) :
    fee (r S) (p f S) + fee (r T) (p f T) + fee (r U) (p f U) ≤ budget (r R) 3 := by
  obtain ⟨_,h⟩ := sends_iff.mp hs.2
  obtain ⟨_,h'⟩ := sends_iff.mp ht.2
  obtain ⟨_,h''⟩ := sends_iff.mp hu.2
  have pair := ((m.fits R).2 _ hs.1 (m.allowed hs)).2.2 _ ht.1 (m.allowed ht)
  apply le_trans _ (pair.2 _ hu.1 (m.allowed hu))
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact fee_anti (denThree_pos ..)
      (m.denThree_bound inj h h' h'' st su tu true (fun _ => larger))
  · exact fee_anti (denThree_pos ..)
      (m.denThree_bound inj h' h h'' st.symm tu su false (by simp))
  · exact fee_anti (denThree_pos ..)
      (m.denThree_bound inj h'' h h' su.symm tu.symm st false (by simp))

theorem Moves.short_fees (m : Moves A E g f r) (inj : DoubleInj A)
    {D : Finset (Cube E)} (family : ∀ S ∈ D, Eligible f r R S) (small : D.card < 4) :
    (∑ S ∈ D, fee (r S) (p f S)) ≤ budget (r R) D.card := by
  by_cases zero : D.card = 0
  · rw [zero,card_eq_zero.mp zero,sum_empty]
    have nn : (0 : ℚ) ≤ allowance (r R) := by exact_mod_cast (m.fits R).1
    unfold budget
    exact add_nonneg nn (by positivity)
  obtain ⟨S,hs,top⟩ := exists_max_image D (p f) (card_pos.mp (by omega))
  have rest := card_erase_add_one hs
  rw [← sum_erase_add _ _ hs,add_comm]
  interval_cases h : D.card
  · contradiction
  · have eq : D.erase S = ∅ := card_eq_zero.mp (by omega)
    rw [eq,sum_empty,add_zero]
    exact m.one_fee (family _ hs)
  · obtain ⟨T,eq⟩ := card_eq_one.mp (show (D.erase S).card = 1 by omega)
    have mem : T ∈ D.erase S := by rw [eq]; simp
    obtain ⟨ne,ht⟩ := mem_erase.mp mem
    rw [eq,sum_singleton]
    exact m.two_fees inj (family _ hs) (family _ ht) ne.symm (top _ ht)
  · obtain ⟨T,U,tu,eq⟩ := card_eq_two.mp (show (D.erase S).card = 2 by omega)
    have mt : T ∈ D.erase S := by rw [eq]; simp
    have mu : U ∈ D.erase S := by rw [eq]; simp
    obtain ⟨st,ht⟩ := mem_erase.mp mt
    obtain ⟨su,hu⟩ := mem_erase.mp mu
    rw [eq,sum_pair tu,← add_assoc]
    exact m.three_fees inj (family _ hs) (family _ ht) (family _ hu)
      st.symm su.symm tu (top _ ht)

end Path
end Research.Modulus
