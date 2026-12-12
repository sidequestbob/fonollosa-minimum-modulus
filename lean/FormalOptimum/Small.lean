import FormalReduction.Result

/-! Sharp classification at the four small optimal moduli, and the one extra gap below 16. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

open Research.Modulus.Small

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem minimal_cases (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 5) :
    (anchored (threshold n) (n-1)).all (binaryTest (threshold n)) = true := by
  interval_cases n <;> decide +kernel

private theorem missing_thirteen : emptyRange 3 13 1 = true := by decide +kernel

lemma small_binary (lo : 2 ≤ n) (hi : n ≤ 5) (eq : M = threshold n)
    (card : A.card = n) (hv : Valid A) : AffineEquivalent A (binaryCoins n M) := by
  have pos : 0 < M := eq.symm ▸ (threshold_attained n lo).1
  let _ : NeZero M := ⟨pos.ne'⟩
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.card)
  let B := A.image (fun x => 1*x+(-a))
  have aff : AffineEquivalent A B := ⟨1,-a,isUnit_one,rfl⟩
  have zero : 0 ∈ B := mem_image.mpr ⟨a,ha,by simp⟩
  obtain ⟨xs,mem,down,len,_,_⟩ := anchored_representation (aff.valid hv) zero
  have bn := aff.card_eq.symm.trans card
  rw [bn] at len mem
  have ok : (anchored M (n-1)).all (binaryTest M) = true := by
    rw [eq]; exact minimal_cases n lo hi
  have bound := Witness.subset_sum_floor hv ha
  have test := binaryTest_sound (by rw [down,bn,len]) (by rw [len,← card]; exact bound)
    (List.all_eq_true.mp ok xs mem)
  rw [down,len] at test
  exact aff.trans test

lemma four_gap (pos : 0 < M) (card : A.card = 4) (hv : Valid A) : M ≠ 13 := by
  let _ : NeZero M := ⟨pos.ne'⟩
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.card)
  let B := A.image (fun x => 1*x+(-a))
  have aff : AffineEquivalent A B := ⟨1,-a,isUnit_one,rfl⟩
  have zero : 0 ∈ B := mem_image.mpr ⟨a,ha,by simp⟩
  obtain ⟨xs,mem,_⟩ := anchored_representation (aff.valid hv) zero
  rw [← aff.card_eq,card] at mem
  intro eq
  exact excludes missing_thirteen (by omega : 13 ≤ M) (by omega) mem

lemma small_spectrum (lo : 2 ≤ A.card) (hi : A.card ≤ 5)
    (pos : 0 < M) (short : M < 2^A.card) (hv : Valid A) :
    ∃ j : ℕ, M + 2^j = 2^A.card ∧ 2^j ≤ A.card := by
  have bound := small_minimum pos lo hi short hv
  have skip := four_gap pos (A:=A)
  have no29 : A.card = 5 → M ≠ 29 := by
    intro e eq
    let _ : NeZero M := ⟨pos.ne'⟩
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.card)
    let B := A.image (fun x => 1*x+(-a))
    have aff : AffineEquivalent A B := ⟨1,-a,isUnit_one,rfl⟩
    have zero : 0 ∈ B := mem_image.mpr ⟨a,ha,by simp⟩
    obtain ⟨xs,mem,_⟩ := anchored_representation (aff.valid hv) zero
    rw [← aff.card_eq,e] at mem
    exact excludes five_labels_29 (by omega : 29 ≤ M) (by omega) mem
  have no13 : A.card = 4 → M ≠ 13 := fun e => skip e hv
  have alt : M+1 = 2^A.card ∨ M+2 = 2^A.card ∨ (M+4 = 2^A.card ∧ 4 ≤ A.card) := by
    interval_cases A.card <;> norm_num [threshold,Nat.log] at bound short ⊢ <;> omega
  rcases alt with a | b | ⟨c,l⟩
  · exact ⟨0,by simpa using a,by rw [pow_zero]; omega⟩
  · exact ⟨1,by simpa using b,by simpa⟩
  · exact ⟨2,c,l⟩

end
#print axioms small_binary
#print axioms small_spectrum
end FormalOptimum
