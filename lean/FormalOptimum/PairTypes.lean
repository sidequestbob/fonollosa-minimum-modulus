import FormalOptimum.PairOrbit
import FormalOptimum.AllCounts

/-! The extra orbit supplies no new pair types. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}


variable {h r : ℕ} {x y : ZMod M}

lemma extra_difference_unit [NeZero h] (hr : 0 < r) (eq : h+1 = 2^r) (i : ℕ) :
    IsUnit ((h : ZMod (2*h))-2^(i+1)) := by
  apply isUnit_of_foldMap
  · rw [map_sub,map_natCast,ZMod.natCast_self,map_pow,map_ofNat,zero_sub]
    exact ((unit_two eq hr).pow _).neg
  · have hh := half_square (m:=h) (j:=0) (r:=r) (by simpa) hr
    rw [sub_mul,hh,if_pos rfl,mul_comm (2^(i+1) : ZMod (2*h)),half_mul_two_pow _ _ (by omega),
      sub_zero]

lemma unit_allowed [NeZero M] (h : IsUnit (x-y)) : allowed j r x y :=
  ⟨0,1,Nat.zero_le _,one_dvd _,by decide,by rw [divisor_unit h]; decide⟩

lemma extra_allowed (hn : 4 ≤ n) (eq : M + 2 = 2^n)
    (x : ZMod M) (hx : x ∈ extraSet n M) (y : ZMod M)
    (hy : y ∈ extraSet n M) (ne : x ≠ y) : allowed 1 (n-1) x y := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [pow_succ] at eq
  have high := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ r by omega)
  let h := 2^r-1
  have size : M = 2*h := by unfold h; omega
  have e : h+1 = 2^r := by unfold h; omega
  let _ : NeZero h := ⟨by omega⟩
  subst M
  rw [extra_form] at hx hy
  rw [Nat.succ_sub_one]
  rcases mem_insert.mp hx with rfl | xc <;> rcases mem_insert.mp hy with rfl | yc
  · contradiction
  · obtain ⟨i,_,rfl⟩ := mem_evenCycle.mp yc
    exact unit_allowed (extra_difference_unit (by omega) e _)
  · obtain ⟨i,_,rfl⟩ := mem_evenCycle.mp xc
    exact (allowed_comm ..).mpr (unit_allowed (extra_difference_unit (by omega) e _))
  · obtain ⟨i,_,rfl⟩ := mem_evenCycle.mp xc
    obtain ⟨k,_,rfl⟩ := mem_evenCycle.mp yc
    exact powers_allowed (by omega) (by rw [pow_one]) ne

theorem pair_criterion (hn : 2 ≤ n) (pos : 0 < M) (eq : M+2^j = 2^n)
    (small : 2^j ≤ n) (scope : 6 ≤ n ∨ M = threshold n) (ne : x ≠ y) :
    (∃ A : Finset (ZMod M), A.card = n ∧ Valid A ∧ x ∈ A ∧ y ∈ A) ↔
      allowed j (n-j) x y := by
  let _ : NeZero M := ⟨pos.ne'⟩
  have hj := deficit_lt small
  constructor
  · rintro ⟨B,card,hv,hx,hy⟩
    have basic := affine_transport (binaryCoins n M) (binary_allowed eq hj) (A:=B) (x:=x) (y:=y)
    rcases scope with large | opt
    · rcases (orbit_cases large pos eq small).mp ⟨card,hv⟩ with aff | ⟨⟨rfl,_⟩,aff⟩
      · exact basic aff hx hy ne
      · exact affine_transport _ (extra_allowed (by omega) (by simpa : M+2 = 2^n)) aff hx hy ne
    · exact basic ((optimal_iff hn opt).mp ⟨card,hv⟩) hx hy ne
  · intro good
    obtain ⟨B,aff,hx,hy⟩ := realize_pair eq hj ne good
    obtain ⟨card,ok⟩ := binary_data hn eq small
    exact ⟨B,aff.card_eq.symm.trans card,aff.valid ok,hx,hy⟩

end
#print axioms pair_criterion
end FormalOptimum
