import FormalOptimum.PairGCD
import FormalOptimum.Spectrum

/-! Which prescribed pairs occur in an affine image of a binary board? -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}


variable {i r d : ℕ} {x y : ZMod M}

def allowed (j r : ℕ) (x y : ZMod M) : Prop :=
  ∃ t s : ℕ, t ≤ j ∧ s ∣ r ∧ 0 < s ∧ divisor (x-y) = 2^t*(2^s-1)

lemma allowed_comm [NeZero M] (x y : ZMod M) : allowed j r x y ↔ allowed j r y x := by
  have e : divisor (x-y) = divisor (y-x) := by rw [← divisor_neg,neg_sub]
  unfold allowed
  rw [e]

lemma allowed_affine [NeZero M] (hu : IsUnit u) (x y v : ZMod M) :
    allowed j r (u*x+v) (u*y+v) ↔ allowed j r x y := by
  unfold allowed
  rw [add_sub_add_right_eq_sub,← mul_sub,divisor_mul hu]

lemma affine_transport [NeZero M] (B : Finset (ZMod M))
    (rule : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → allowed j r a b)
    (aff : AffineEquivalent B A) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) : allowed j r x y := by
  obtain ⟨u,v,unit,rfl⟩ := aff
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact (allowed_affine unit _ _ _).mpr (rule _ ha _ hb (by rintro rfl; contradiction))

lemma pair_modulus (eq : M + 2^j = 2^n) (hj : j < n) :
    M = 2^j*(2^(n-j)-1) := by
  rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le hj.le]
  omega

lemma forward_allowed (hr : 0 < r) (eq : M = 2^j*(2^r-1)) {a b : ℕ} (lt : a < b) :
    allowed j r ((2 : ZMod M)^b) (2^a) := by
  refine ⟨min a j,r.gcd (b-a),min_le_right ..,Nat.gcd_dvd_left ..,Nat.gcd_pos_of_pos_left _ hr,?_⟩
  have d := difference_value hr (show 0 < b-a by omega) eq a
  rwa [Nat.add_sub_of_le lt.le] at d

lemma powers_allowed [NeZero M] (hr : 0 < r) (eq : M = 2^j*(2^r-1)) {a b : ℕ}
    (ne : (2 : ZMod M)^a ≠ 2^b) : allowed j r ((2 : ZMod M)^a) (2^b) := by
  rcases lt_trichotomy a b with lt | e | lt
  · exact (allowed_comm ..).mpr (forward_allowed hr eq lt)
  · exact (ne (by rw [e])).elim
  · exact forward_allowed hr eq lt

lemma binary_allowed [NeZero M] (eq : M + 2^j = 2^n) (hj : j < n)
    (x : ZMod M) (hx : x ∈ binaryCoins n M) (y : ZMod M)
    (hy : y ∈ binaryCoins n M) (ne : x ≠ y) : allowed j (n-j) x y := by
  obtain ⟨a,_,rfl⟩ := mem_binaryCoins.mp hx
  obtain ⟨b,_,rfl⟩ := mem_binaryCoins.mp hy
  exact powers_allowed (by omega) (pair_modulus eq hj) ne

/-- For every possible divisor choose powers whose exponents differ by
its Mersenne index. The endpoint t+s=n would give the zero difference. -/
lemma realize_pair [NeZero M] (eq : M + 2^j = 2^n) (hj : j < n)
    (ne : x ≠ y) (good : allowed j (n-j) x y) :
    ∃ B, AffineEquivalent (binaryCoins n M) B ∧ x ∈ B ∧ y ∈ B := by
  obtain ⟨t,s,tj,sd,sp,value⟩ := good
  have form := pair_modulus eq hj
  have sr := Nat.le_of_dvd (show 0 < n-j by omega) sd
  have ts : t+s < n := by
    by_contra! h
    have e : divisor (x-y) = M := by
      rw [value,show t = j by omega,show s = n-j by omega]
      exact form.symm
    exact ne (sub_eq_zero.mp ((divisor_full _).mp e))
  have same := difference_value (by omega : 0 < n-j) sp form t
  rw [min_eq_left tj,Nat.gcd_eq_right sd] at same
  obtain ⟨a,unit,matchXY⟩ := unit_equiv (value.trans same.symm)
  let v := y-a*2^t
  refine ⟨_,⟨a,v,unit,rfl⟩,mem_image.mpr ⟨_,mem_binaryCoins.mpr ⟨t+s,ts,rfl⟩,?_⟩,
    mem_image.mpr ⟨_,mem_binaryCoins.mpr ⟨t,by omega,rfl⟩,?_⟩⟩
  · dsimp [v]
    linear_combination -matchXY
  · dsimp [v]; ring

end
#print axioms realize_pair
#print axioms binary_allowed
end FormalOptimum
