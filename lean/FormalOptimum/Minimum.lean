import FormalOptimum.Spectrum
import FormalOptimum.Action
import FormalOptimum.Rigidity

/-! The number of optimal sets, as subsets of the given cyclic group. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}


def count (n M : ℕ) := Nat.card {A : Finset (ZMod M) // A.card = n ∧ Valid A}

lemma count_of_iff (B : Finset (ZMod M))
    (rule : ∀ A : Finset (ZMod M), (A.card = n ∧ Valid A) ↔ AffineEquivalent B A) :
    count n M = Nat.card (Images B) :=
  Nat.card_congr (Equiv.subtypeEquivRight rule)

lemma even_modulus (hn : 2 ≤ n) (eq : M + 2^j = 2^n) (big : 0 < j) : 2 ∣ M := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero big.ne'
  rw [pow_succ, show 2^n = 2^(n-1)*2 by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]] at eq
  omega

lemma binary_even_count (hn : 3 ≤ n) (eq : M + 2^j = 2^n) (small : 2^j ≤ n)
    (big : 0 < j) : Nat.card (Images (binaryCoins n M)) = M*M.totient := by
  let _ : NeZero M := ⟨(lt_trans (by positivity) (binary_strict_large hn eq small)).ne'⟩
  have one := stab_one (A := binaryCoins n M) (fun _ _ =>
    even_stabilizer hn eq small (even_modulus (by omega) eq big))
  have nc := images_times_stab (binaryCoins n M)
  rwa [one,mul_one] at nc

theorem optimal_count (hn : 3 ≤ n) (eq : M = threshold n) :
    count n M = M*M.totient := by
  obtain ⟨_,_,deficit,small⟩ := threshold_data (by omega) eq
  rw [count_of_iff (binaryCoins n M) (fun _ => optimal_iff (by omega) eq)]
  exact binary_even_count hn deficit small (Nat.log_pos (by decide) (by omega))

theorem pair_count : count 2 2 = 1 := by
  obtain ⟨card,ok⟩ := threshold_binary (n:=2) (M:=2) (by decide) (by decide)
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨_,card,ok⟩,?_⟩
  intro A
  apply Subtype.ext
  have eq (S : Finset (ZMod 2)) (h : S.card = 2) : S = univ := by
    exact eq_univ_of_card S (by rwa [ZMod.card])
  exact (eq A.val A.property.1).trans (eq _ card).symm

end
#print axioms optimal_count
#print axioms pair_count
end FormalOptimum
