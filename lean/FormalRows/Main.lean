import FormalRows.Single
import FormalRows.Imbalance

/-!
Main signed-row estimates for balanced families of rank at least two.
The same imports expose `3's other estimates, including the strict
one-third bound, the gain-one bound and the low-rank multiplicities.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem Fixed.balanced_small (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 67/256 := by
  by_cases none : (rankRows s P 2).card = 0
  · have large (i : ι) (hi : i ∈ s) : 3 ≤ (P i).card := by
      have ne : (P i).card ≠ 2 := by
        intro eq
        have := card_pos.mpr (show (rankRows s P 2).Nonempty from ⟨i,mem_filter.mpr ⟨hi,eq⟩⟩)
        omega
      have := big i hi
      omega
    exact (h.balanced_large board bal large).trans (by norm_num)
  by_cases one : (rankRows s P 2).card = 1
  · exact h.balanced_single board bal big one
  exact (h.balanced_multiple board bal big (by omega)).trans (by norm_num)

theorem Fixed.balanced_slope (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤
      67/256 + 3/512 - (3/512) * (rankRows s P 2).card := by
  by_cases multiple : 2 ≤ (rankRows s P 2).card
  · have count : ((rankRows s P 2).card : ℚ) ≤ 3 := by exact_mod_cast h.rank_two_count board bal
    linarith only [count,h.balanced_multiple board bal big multiple]
  · have count : ((rankRows s P 2).card : ℚ) ≤ 1 := by
      exact_mod_cast (show (rankRows s P 2).card ≤ 1 by omega)
    linarith only [count,h.balanced_small board bal big]

end
end Research.Modulus.SignedRows
