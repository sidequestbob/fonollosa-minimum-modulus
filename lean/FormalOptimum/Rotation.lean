import FormalOptimum.Cosets
import FormalOptimum.Rigidity

/-! Every nonconstant affine image of a doubling cycle inside the set is a rotation. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

open Orbit Deletion
variable {C D S T : Finset (ZMod M)} {g x y z : ZMod M}

variable [NeZero M]

/-- The translation has to vanish. Neither invertibility of the
multiplier nor a lower bound on the size of C relative to A is assumed. -/
theorem center_fixed (h : Stable A C) (hg : g ∈ C) (nz : u*g ≠ 0)
    (inside : ∀ a ∈ C, u*a+v ∈ A) : v = 0 := by
  let f (z : ZMod M) := u*z+v
  have within := coset_image h hg nz inside
  have first := within _ hg
  have second := within _ (h.closed hg)
  have third := within _ (h.closed (h.closed hg))
  have apart : f g ≠ f (g+g) := by
    intro e
    unfold f at e
    rw [mul_add] at e
    exact nz (by linear_combination -e)
  have different : f (g+g) ≠ f ((g+g)+(g+g)) := by
    intro e
    apply apart
    apply core_inj h first second
    change f g + f g = f (g+g) + f (g+g)
    unfold f at e ⊢
    linear_combination e
  apply common_translate h.valid (h.sub second) (h.sub third)
  · convert h.sub (h.closed first) using 1
    ring
  · convert h.sub (h.closed second) using 1
    ring
  · exact fun eq => different (core_inj h second third eq)

omit [NeZero M] in
lemma core_rotation (h : Stable A C) (hg : g ∈ C) (ug : u*g ∈ C) :
    C.image (fun z => u*z) = C := by
  have first := core_orbit h hg
  have other := core_orbit h ug
  nth_rw 1 [← first]
  refine Eq.trans ?_ other
  rw [image_image]
  congr 1
  funext k
  simp only [Function.comp_apply,Orbit.iterate]
  ring

/-- All affine maps on a stable cycle with image inside A, including
the constant maps. A nonconstant map permutes that cycle by rotation. -/
theorem affine_cycle_iff (h : Stable A C) (hg : g ∈ C) :
    (∀ a ∈ C, u*a+v ∈ A) ↔
      (u*g = 0 ∧ v ∈ A) ∨ (v = 0 ∧ C.image (fun z => u*z) = C) := by
  constructor
  · intro inside
    by_cases zero : u*g = 0
    · exact Or.inl ⟨zero,by simpa [zero] using inside _ hg⟩
    have e := center_fixed h hg zero inside
    have mem := coset_image h hg zero inside _ hg
    rw [e,add_zero] at mem
    exact Or.inr ⟨e,core_rotation h hg mem⟩
  rintro (⟨zero,ha⟩ | ⟨rfl,eq⟩) a hc
  · rw [← core_orbit h hg] at hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    rw [Orbit.iterate,mul_left_comm,zero,mul_zero,zero_add]
    exact ha
  · apply h.sub
    rw [add_zero,← eq]
    exact mem_image_of_mem _ hc

theorem symmetry_center (h : Stable A C) (large : 2 ≤ C.card)
    (unit : IsUnit u) (symmetry : A.image (fun z => u*z+v) = A) :
    v = 0 ∧ C.image (fun z => u*z) = C := by
  obtain ⟨g,hg⟩ := card_pos.mp (by omega : 0 < C.card)
  have inside (a) (ha : a ∈ C) : u*a+v ∈ A :=
    symmetry ▸ mem_image_of_mem (fun z => u*z+v) (h.sub ha)
  apply ((affine_cycle_iff h hg).mp inside).resolve_left
  rintro ⟨zero,_⟩
  have nz : g ≠ 0 := fun e => h.no_zero large (e ▸ h.sub hg)
  exact nz (unit.mul_right_injective (zero.trans (mul_zero u).symm))

end
#print axioms affine_cycle_iff
#print axioms symmetry_center
end FormalOptimum
