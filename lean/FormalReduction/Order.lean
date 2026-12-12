import FormalReduction.Outside

/-!
The orbit length and the order of its generator. The subgroup
lower bound uses only injectivity of anchored subset sums.
-/

namespace Research.Modulus
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)} {g : ZMod N}

namespace Orbit

def iterate (g : ZMod N) (k : ℕ) := (2 : ZMod N)^k * g

@[simp] theorem iterate_zero (g : ZMod N) : iterate g 0 = g := by simp [iterate]

theorem iterate_step (g : ZMod N) (k : ℕ) :
    iterate g (k+1) = iterate g k + iterate g k := by
  rw [iterate,pow_succ',mul_assoc,two_mul]
  rfl

theorem iterate_add (g : ZMod N) (k j : ℕ) :
    iterate g (k+j) = iterate (iterate g j) k := by
  simp [iterate,pow_add,mul_assoc]

theorem Stable.iter_mem (h : Stable A C) (hg : g ∈ C) (k : ℕ) : iterate g k ∈ C := by
  induction k with
  | zero => rwa [iterate_zero]
  | succ k ih => rw [iterate_step]; exact h.closed ih

theorem Stable.iter_inj (h : Stable A C) (inj : DoubleInj A) (k : ℕ) :
    Set.InjOn (fun x : ZMod N => iterate x k) ↑C := by
  intro x hx y hy eq
  induction k with
  | zero => simpa using eq
  | succ k ih =>
    apply ih
    apply inj (h.sub (h.iter_mem hx k)) (h.sub (h.iter_mem hy k))
    change iterate x k + iterate x k = iterate y k + iterate y k
    rwa [← iterate_step,← iterate_step]

theorem Stable.period_exists (h : Stable A C) (inj : DoubleInj A) (hg : g ∈ C) :
    ∃ k : ℕ, 0 < k ∧ k ≤ C.card ∧ iterate g k = g := by
  have maps : Set.MapsTo (iterate g) ↑(range (C.card+1)) ↑C :=
    fun k _ => h.iter_mem hg k
  obtain ⟨i,hi,j,hj,diff,eq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by rw [card_range]; omega) maps
  have reduce (u v : ℕ) (lt : u < v) (hv : v ∈ range (C.card+1))
      (same : iterate g u = iterate g v) :
      ∃ k : ℕ, 0 < k ∧ k ≤ C.card ∧ iterate g k = g := by
    have := mem_range.mp hv
    refine ⟨v-u,by omega,by omega,h.iter_inj inj u (h.iter_mem hg _) hg ?_⟩
    change iterate (iterate g (v-u)) u = iterate g u
    rw [← iterate_add,Nat.add_sub_of_le lt.le,same]
  rcases lt_or_gt_of_ne diff with lt | lt
  · exact reduce i j lt hj eq
  · exact reduce j i lt hi eq.symm

/-- The first return already has length exactly the size of C,
since any shorter orbit would be a proper stable subset. -/
theorem Stable.orbit (h : Stable A C) (inj : DoubleInj A) (hg : g ∈ C) :
    iterate g C.card = g ∧ (range C.card).image (iterate g) = C := by
  obtain ⟨k,pos,le,eq⟩ := h.period_exists inj hg
  let D := (range k).image (iterate g)
  have sub : D ⊆ C := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h.iter_mem hg _
  have mem : g ∈ D := mem_image.mpr ⟨0,mem_range.mpr pos,iterate_zero _⟩
  have closed (x) (hx : x ∈ D) : x+x ∈ D := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [← iterate_step]
    have := mem_range.mp hi
    by_cases last : i+1 = k
    · rwa [last,eq]
    exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩
  have covers := h.forces_stable inj (sub.trans h.sub) ⟨g,mem⟩ closed
  have size : C.card ≤ k := (card_le_card covers).trans
    (card_image_le.trans (card_range _).le)
  rw [le_antisymm size le]
  exact ⟨eq,Subset.antisymm sub covers⟩

end Orbit

/-- Anchored lower bound in the generated subgroup, with no
assumption that this subgroup is the ambient group. -/
theorem anchored_order_floor [NeZero N] (hv : Valid A) (hg : g ∈ C)
    (sub : C ⊆ A) (contained : ∀ x ∈ C, x ∈ AddSubgroup.zmultiples g) :
    2^(C.card-1) ≤ addOrderOf g := by
  classical
  let H := AddSubgroup.zmultiples g
  let K := C.erase g
  have less : K ⊆ A.erase g := erase_subset_erase _ sub
  have inside (S : Cube K) : extMark g S.val ∈ H := by
    apply H.sub_mem
    · exact H.multiset_sum_mem _ (fun x hx =>
        contained x (mem_of_mem_erase (Deletion.subset S hx)))
    · exact H.nsmul_mem (AddSubgroup.mem_zmultiples g) _
  let f (S : Cube K) : H := ⟨_,inside S⟩
  have inj : Function.Injective f := by
    intro S T eq
    exact exterior_mark_injective hv (sub hg) ((erase_subset g C).trans sub)
      (notMem_erase _ _) (congrArg Subtype.val eq)
  have count := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,card_powerset,show K.card = C.card-1 from card_erase_of_mem hg,
    Fintype.card_zmultiples] at count
  exact count

namespace Orbit

theorem Stable.order [NeZero N] (h : Stable A C) (inj : DoubleInj A) (hg : g ∈ C) :
    addOrderOf g + 1 = 2^C.card := by
  obtain ⟨period,orbit⟩ := h.orbit inj hg
  have contained (x) (hx : x ∈ C) : x ∈ AddSubgroup.zmultiples g := by
    rw [← orbit] at hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have mem := (AddSubgroup.zmultiples g).nsmul_mem (AddSubgroup.mem_zmultiples g) (2^i)
    simpa [nsmul_eq_mul,iterate] using mem
  have floor := anchored_order_floor h.valid hg h.sub contained
  have pos := card_pos.mpr (show C.Nonempty from ⟨g,hg⟩)
  have pow : 2^C.card = 2^(C.card-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel pos]
  have dvd : addOrderOf g ∣ 2^C.card-1 := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [nsmul_eq_mul,Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)),Nat.cast_one,
      Nat.cast_pow,Nat.cast_ofNat,sub_mul,one_mul,sub_eq_zero]
    exact period
  have nn := Nat.one_le_pow (C.card-1) 2 (by decide)
  have eq := Nat.eq_of_dvd_of_lt_two_mul (by omega) dvd (by omega)
  omega

end Orbit
end Research.Modulus

#print axioms Research.Modulus.Orbit.Stable.order
