import FormalOptimum.Spacing

/-! A doubling cycle has a unique coset with more than one label at arbitrary positive order. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

open Orbit Deletion
variable {C D S T : Finset (ZMod M)} {g x y z : ZMod M}

variable [NeZero M]

lemma outside_not_mem (h : Stable A C) (hg : g ∈ C) (hx : x ∈ A)
    (out : x ∉ C) : x ∉ AddSubgroup.zmultiples g := by
  intro mem
  have wrong := outside_distinct h hg (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hx,out⟩))
    (empty_subset _) (by simpa using mem)
  simp at wrong

/-- In particular, even if the remaining labels form antipodal pairs,
a coset of the cycle subgroup contains two labels only on the cycle. -/
theorem coset_unique (h : Stable A C) (hg : g ∈ C)
    (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    (same : x-y ∈ AddSubgroup.zmultiples g) : x ∈ C ∧ y ∈ C := by
  let H := AddSubgroup.zmultiples g
  by_cases xc : x ∈ C
  · have yh : y ∈ H := by
      simpa using H.sub_mem (core_mem h hg xc) same
    exact ⟨xc,Classical.byContradiction fun yc => outside_not_mem h hg hy yc yh⟩
  by_cases yc : y ∈ C
  · have xh : x ∈ H := by
      simpa using H.add_mem same (core_mem h hg yc)
    exact (outside_not_mem h hg hx xc xh).elim
  have wrong := outside_distinct h hg (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hx,xc⟩))
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hy,yc⟩)) (by simpa using same)
  exact (ne (singleton_inj.mp wrong)).elim

lemma times_core (h : Stable A C) (hg : g ∈ C) (hx : x ∈ C) (u : ZMod M) :
    u*x ∈ AddSubgroup.zmultiples g := by
  have mem := (AddSubgroup.zmultiples g).nsmul_mem (core_mem h hg hx) u.val
  simpa [nsmul_eq_mul] using mem

/-- Any affine map that is nonconstant on C and takes it into A must
take it into the very same C. The multiplier can be a nonunit. -/
lemma coset_image (h : Stable A C) (hg : g ∈ C) (nz : u*g ≠ 0)
    (inside : ∀ a ∈ C, u*a+v ∈ A) : ∀ a ∈ C, u*a+v ∈ C := by
  have pair (a) (ha : a ∈ C) (ne : u*g+v ≠ u*a+v) : u*g+v ∈ C ∧ u*a+v ∈ C := by
    refine coset_unique h hg (inside _ hg) (inside _ ha) ne ?_
    rw [add_sub_add_right_eq_sub]
    exact (AddSubgroup.zmultiples g).sub_mem (times_core h hg hg u) (times_core h hg ha u)
  have first : u*g+v ∈ C := by
    refine (pair _ (h.closed hg) ?_).1
    intro e
    rw [mul_add] at e
    exact nz (by linear_combination -e)
  intro x hx
  by_cases e : u*g+v = u*x+v
  · exact e ▸ first
  exact (pair x hx e).2

end
#print axioms coset_unique
#print axioms coset_image
end FormalOptimum
