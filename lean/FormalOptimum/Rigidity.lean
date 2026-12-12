import FormalReduction.Result

/-! An affine symmetry fixes a sufficiently visible doubling center. Antipodal pairs are allowed. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}


variable {x y a b : ZMod M}

private lemma swaps (ok : Valid A) (hx : x ∈ A) (hy : y ∈ A)
    (hxv : x+v ∈ A) (hyv : y+v ∈ A) (xy : x ≠ y) (nz : v ≠ 0) : x = y+v := by
  by_contra miss
  let L : Multiset (ZMod M) := {x,y+v}
  let R : Multiset (ZMod M) := {y,x+v}
  have nd : L.Nodup := by simp [L,miss]
  have sub : L ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro w hw
    simp [L] at hw
    rcases hw with rfl | rfl <;> assumption
  have within : ∀ w ∈ R, w ∈ A := by
    intro w hw
    simp [R] at hw
    rcases hw with rfl | rfl <;> assumption
  have total : R.sum = L.sum := by simp [R,L,add_left_comm]
  have same := subword_eq_of_valid ok sub within (by simp [R,L]) total
  have imp : x ∈ R := by rw [same]; simp [L]
  have neq : x ≠ x + v := fun eq => nz (by simpa using eq.symm)
  simp [R,xy,neq] at imp

/-- Two distinct points and a common nonzero translate can lie in a valid
set only if the translation interchanges the two. -/
lemma common_translate (ok : Valid A) (hx : x ∈ A) (hy : y ∈ A)
    (hxv : x+v ∈ A) (hyv : y+v ∈ A) (ne : x+x ≠ y+y) : v = 0 := by
  by_contra nz
  have xy : x ≠ y := by rintro rfl; contradiction
  have one := swaps ok hx hy hxv hyv xy nz
  have two := swaps ok hy hx hyv hxv xy.symm nz
  apply ne
  linear_combination one - two

/-- If two inputs whose fourth multiples differ double inside the set both
before and after applying the symmetry, its translation parameter is zero. -/
lemma fixes_zero (ok : Valid A) (unit : IsUnit u)
    (hx : u*(x+x)+v ∈ A) (hy : u*(y+y)+v ∈ A)
    (dx : (u*x+v)+(u*x+v) ∈ A) (dy : (u*y+v)+(u*y+v) ∈ A)
    (ne : (x+x)+(x+x) ≠ (y+y)+(y+y)) : v = 0 := by
  apply common_translate ok hx hy
  · convert dx using 1
    ring
  · convert dy using 1
    ring
  · intro eq
    apply ne
    apply unit.mul_right_injective
    dsimp
    linear_combination eq

lemma four_distinct (large : 4 < M) :
    ((1 : ZMod M)+1)+(1+1) ≠ (2+2)+(2+2) := by
  intro eq
  have zero : ((4 : ℕ) : ZMod M) = 0 := by
    norm_num
    linear_combination -eq
  have val := ZMod.val_natCast_of_lt large
  rw [zero,ZMod.val_zero] at val
  contradiction

lemma binary_stabilizer (hn : 3 ≤ n) (eq : M + 2^j = 2^n) (small : 2^j ≤ n)
    (unit : IsUnit u)
    (symmetry : (binaryCoins n M).image (fun x => u*x+v) = binaryCoins n M) :
    v = 0 ∧ u ∈ binaryCoins n M := by
  have ok := valid_binary_of_deficit (by omega) eq small
  have large := binary_strict_large hn eq small
  have low := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n-1 by omega)
  have length : j < n := lt_of_lt_of_le Nat.lt_two_pow_self small
  have closed (x) (hx : x ∈ binaryCoins n M) : x+x ∈ binaryCoins n M := by
    simpa using binary_closed eq length x hx
  have perm (x) (hx : x ∈ binaryCoins n M) : u*x+v ∈ binaryCoins n M := by
    rw [← symmetry]
    exact mem_image_of_mem _ hx
  have first : (1 : ZMod M) ∈ binaryCoins n M := mem_binaryCoins.mpr ⟨0,by omega,pow_zero _⟩
  have second : (2 : ZMod M) ∈ binaryCoins n M := mem_binaryCoins.mpr ⟨1,by omega,pow_one _⟩
  have zero := fixes_zero ok unit (perm _ (closed _ first)) (perm _ (closed _ second))
    (closed _ (perm _ first)) (closed _ (perm _ second)) (four_distinct (by omega))
  exact ⟨zero,by simpa [zero] using perm _ first⟩

lemma even_stabilizer (hn : 3 ≤ n) (eq : M + 2^j = 2^n) (small : 2^j ≤ n)
    (even : 2 ∣ M) (unit : IsUnit u)
    (symmetry : (binaryCoins n M).image (fun x => u*x+v) = binaryCoins n M) :
    u = 1 ∧ v = 0 := by
  obtain ⟨zero,mem⟩ := binary_stabilizer hn eq small unit symmetry
  obtain ⟨i,_,rfl⟩ := mem_binaryCoins.mp mem
  cases i with
  | zero => exact ⟨pow_zero _,zero⟩
  | succ i =>
    rw [pow_succ'] at unit
    have two := (IsUnit.mul_iff.mp unit).1
    have coprime := (ZMod.isUnit_iff_coprime 2 M).mp (by simpa)
    exact absurd (coprime.eq_one_of_dvd even) (by decide)

end
#print axioms common_translate
#print axioms even_stabilizer
end FormalOptimum
