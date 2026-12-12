import FormalOptimum.Extra
import FormalOptimum.Minimum

/-! Exact counts of all valid sets at every modulus below the cube for n ≥ 6. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}


lemma extra_data (hn : 4 ≤ n) (eq : M + 2 = 2^n) (even : Even n) :
    (extraSet n M).card = n ∧ DoubleInj (extraSet n M) ∧ Valid (extraSet n M) ∧
    Nat.card (Stab (extraSet n M)) = n-1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [pow_succ] at eq
  have high := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ r by omega)
  have size : M = 2*(2^r-1) := by omega
  subst M
  have e : 2^r-1+1 = 2^r := by omega
  obtain ⟨c,d,v⟩ := extra_facts (by omega) e
  exact ⟨c,d,v.mpr even,extra_stab_size (by omega) e even⟩

lemma binary_collision (hn : 2 ≤ n) (eq : M + 2 = 2^n) :
    ¬ DoubleInj (binaryCoins n M) := by
  have e : M + 2^1 = 2^n := by simpa
  have card := binaryCoins_card_of_large
    (large_binary_modulus e (show 1 < n by omega))
  have distinct : Set.InjOn (fun i => (2 : ZMod M)^i) ↑(range n) :=
    card_image_iff.mp (card.trans (card_range _).symm)
  intro inj
  have first : (2 : ZMod M)^0 ∈ binaryCoins n M := mem_binaryCoins.mpr ⟨0,by omega,rfl⟩
  have last : (2 : ZMod M)^(n-1) ∈ binaryCoins n M := mem_binaryCoins.mpr ⟨n-1,by omega,rfl⟩
  have dbl : (2 : ZMod M)^0 + 2^0 = 2^(n-1)+2^(n-1) := by
    rw [← two_mul,← two_mul,← pow_succ',← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n),
      binary_wrap e]
  have e' := distinct (mem_range.mpr (by omega : 0 < n)) (mem_range.mpr (by omega : n-1 < n))
    (inj first last dbl)
  omega

lemma orbit_cases (hn : 6 ≤ n) (pos : 0 < M) (eq : M+2^j = 2^n) (small : 2^j ≤ n) :
    (A.card = n ∧ Valid A) ↔ AffineEquivalent (binaryCoins n M) A ∨
      ((j = 1 ∧ Even n) ∧ AffineEquivalent (extraSet n M) A) := by
  constructor
  · rintro ⟨rfl,hv⟩
    have short : M < 2^A.card := by
      have : 0 < 2^j := by positivity
      omega
    rcases (Fonollosa.classification pos hn short).mp hv with ⟨_,_,_,_,aff⟩ | extra
    · exact Or.inl aff.symm
    have value := exceptional_value (by omega) extra
    have one : j = 1 := Nat.pow_right_injective (by decide : 2 ≤ 2)
      (by change 2^j = (2 : ℕ)^1; omega)
    obtain ⟨parity,h,rfl,_,aff⟩ := extra
    exact Or.inr ⟨⟨one,parity⟩,by simpa [extraSet] using aff.symm⟩
  · rintro (aff | ⟨⟨rfl,parity⟩,aff⟩)
    · obtain ⟨card,ok⟩ := binary_data (by omega) eq small
      exact ⟨aff.card_eq.symm.trans card,aff.valid ok⟩
    · obtain ⟨card,_,ok,_⟩ := extra_data (by omega) (by simpa : M+2 = 2^n) parity
      exact ⟨aff.card_eq.symm.trans card,aff.valid ok⟩

lemma binary_number (hn : 3 ≤ n) (eq : M + 2^j = 2^n) (small : 2^j ≤ n) :
    Nat.card (Images (binaryCoins n M)) = if j = 0 then M*M.totient/n else M*M.totient := by
  by_cases zero : j = 0
  · rw [if_pos zero]
    subst j
    rw [← odd_images (M:=M) hn (by simpa),Nat.mul_div_cancel _ (by omega : 0 < n)]
  · rw [if_neg zero]
    exact binary_even_count hn eq small (by omega)

theorem count_exact (hn : 6 ≤ n) (pos : 0 < M) (eq : M+2^j = 2^n) (small : 2^j ≤ n) :
    count n M = (if j = 0 then M*M.totient/n else M*M.totient) +
      (if j = 1 ∧ Even n then M*M.totient/(n-1) else 0) := by
  let _ : NeZero M := ⟨pos.ne'⟩
  rw [← binary_number (by omega) eq small]
  by_cases caseE : j = 1 ∧ Even n
  · rw [if_pos caseE]
    obtain ⟨rfl,parity⟩ := caseE
    have e : M + 2 = 2^n := by simpa
    obtain ⟨_,di,_,st⟩ := extra_data (by omega) e parity
    have non := binary_collision (by omega) e
    have num := images_times_stab (extraSet n M)
    rw [st] at num
    have bij : {A : Finset (ZMod M) // A.card = n ∧ Valid A} ≃
        Images (binaryCoins n M) ⊕ Images (extraSet n M) := by
      refine (Equiv.subtypeEquivRight ?_).trans (subtypeOrEquiv _ _ ?_)
      · intro B
        simpa [parity] using (orbit_cases (A:=B) hn pos eq small)
      · apply Pi.disjoint_iff.mpr
        intro B
        apply Prop.disjoint_iff.mpr
        rintro ⟨ab,eb⟩
        exact non (ab.symm.doubleInj (eb.doubleInj di))
    rw [count,Nat.card_congr bij,Nat.card_sum,← num,Nat.mul_div_cancel _ (by omega : 0 < n-1)]
  · rw [if_neg caseE,add_zero]
    apply count_of_iff
    intro B
    simpa [caseE] using (orbit_cases (A:=B) hn pos eq small)

end
#print axioms count_exact
end FormalOptimum
