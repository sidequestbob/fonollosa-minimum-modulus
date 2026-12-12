import FormalOptimum.Small
import Fonollosa

/-! All deficits and the unique optimal orbit, including the small boundaries. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}


lemma exceptional_value (lo : 2 ≤ A.card) (extra : EvenException A) :
    M + 2 = 2^A.card := by
  obtain ⟨_,h,rfl,eq,_⟩ := extra
  rw [show 2^A.card = 2^(A.card-1)*2 by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ A.card)]]
  omega

lemma deficit_lt (small : 2^j ≤ n) : j < n :=
  lt_of_lt_of_le Nat.lt_two_pow_self small

lemma threshold_data (hn : 2 ≤ n) (eq : M = threshold n) :
    0 < M ∧ M < 2^n ∧ M + 2^(Nat.log 2 n) = 2^n ∧ 2^(Nat.log 2 n) ≤ n := by
  have small : 2^(Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have short : 2^(Nat.log 2 n) < 2^n := small.trans_lt Nat.lt_two_pow_self
  have pos : 0 < 2^(Nat.log 2 n) := by positivity
  unfold threshold at eq
  omega

lemma binary_data (hn : 2 ≤ n) (deficit : M + 2^j = 2^n) (small : 2^j ≤ n) :
    (binaryCoins n M).card = n ∧ Valid (binaryCoins n M) :=
  ⟨binaryCoins_card_of_large (large_binary_modulus deficit (deficit_lt small)),
    valid_binary_of_deficit hn deficit small⟩

lemma threshold_binary (hn : 2 ≤ n) (eq : M = threshold n) :
    (binaryCoins n M).card = n ∧ Valid (binaryCoins n M) := by
  obtain ⟨_,_,deficit,small⟩ := threshold_data hn eq
  exact binary_data hn deficit small

theorem spectrum (hn : 2 ≤ n) (pos : 0 < M) (short : M < 2^n) :
    (∃ A : Finset (ZMod M), A.card = n ∧ Valid A) ↔
      ∃ j : ℕ, M + 2^j = 2^n ∧ 2^j ≤ n := by
  constructor
  · rintro ⟨A,rfl,hv⟩
    by_cases sm : A.card ≤ 5
    · exact small_spectrum hn sm pos short hv
    rcases (Fonollosa.classification pos (by omega : 6 ≤ A.card) short).mp hv with
      ⟨j,_,eq,bound,_⟩ | extra
    · exact ⟨j,eq,bound⟩
    · exact ⟨1,by simpa using exceptional_value hn extra,by simpa⟩
  · rintro ⟨j,eq,bound⟩
    exact ⟨_,binary_data hn eq bound⟩

theorem optimal_iff (hn : 2 ≤ n) (eq : M = threshold n) :
    (A.card = n ∧ Valid A) ↔ AffineEquivalent (binaryCoins n M) A := by
  constructor
  · rintro ⟨rfl,hv⟩
    apply AffineEquivalent.symm
    by_cases sm : A.card ≤ 5
    · exact small_binary hn sm eq rfl hv
    obtain ⟨pos,short,deficit,_⟩ := threshold_data hn eq
    rcases (Fonollosa.classification pos (by omega : 6 ≤ A.card) short).mp hv with
      ⟨_,_,_,_,aff⟩ | extra
    · exact aff
    have low : 2 ≤ Nat.log 2 A.card :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) (by norm_num; omega)
    have big := Nat.pow_le_pow_right (by decide : 0 < 2) low
    have two := exceptional_value hn extra
    omega
  · intro equiv
    obtain ⟨card,ok⟩ := threshold_binary hn eq
    exact ⟨equiv.card_eq.symm.trans card,equiv.valid ok⟩

end
#print axioms spectrum
#print axioms optimal_iff
end FormalOptimum
