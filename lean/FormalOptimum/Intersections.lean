import FormalOptimum.Restrictions
import FormalOptimum.Rigidity

/-! Distinct centered cycles generate subgroups with trivial intersection. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

open Orbit Deletion
variable {C D S T : Finset (ZMod M)} {g x y z : ZMod M}

lemma turn_to (p : Stable D D) (hx : x ∈ D) (hy : y ∈ D) :
    ∃ k : ℕ, Orbit.iterate x k = y := by
  have mem : y ∈ (range D.card).image (Orbit.iterate x) := by
    rwa [core_orbit p hx]
  obtain ⟨k,_,eq⟩ := mem_image.mp mem
  exact ⟨_,eq⟩

lemma all_inside [NeZero M] (h : Stable A C) (hg : g ∈ C)
    (p : Stable D D) (ss : S ⊆ D) (nonempty : S.Nonempty) (miss : ¬ D ⊆ S)
    (within : ∀ a ∈ D, a+v ∈ A) (eq : S.val.sum ∈ AddSubgroup.zmultiples g) :
    ∀ x ∈ D, x+v ∈ C := by
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨b,hb,out⟩ := not_subset.mp miss
  intro x hx
  by_contra nc
  obtain ⟨k,ek⟩ := turn_to p (ss ha) hx
  obtain ⟨l,el⟩ := turn_to p hb hx
  have mem : x+v ∈ turned v S k \ C :=
    mem_sdiff.mpr ⟨mem_image.mpr ⟨a,ha,by rw [ek]⟩,nc⟩
  rw [turned_same h hg p ss within eq k l] at mem
  obtain ⟨y,hy,ey⟩ := mem_image.mp (mem_sdiff.mp mem).1
  have same := p.iter_inj (core_inj p) l (ss hy) hb ((add_right_cancel ey).trans el.symm)
  exact out (same ▸ hy)

lemma included_cycles (h : Stable A C) (p : Stable D D) (large : 2 ≤ D.card)
    (inc : ∀ x ∈ D, x+v ∈ C) : v = 0 ∧ D = C := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have first := inc _ (p.closed hx)
  have second := inc _ (p.closed hy)
  have zero : v = 0 := by
    apply common_translate h.valid (h.sub first) (h.sub second)
    · convert h.sub (h.closed (inc x hx)) using 1
      abel
    · convert h.sub (h.closed (inc y hy)) using 1
      abel
    · intro eq
      exact ne (core_inj p hx hy (add_right_cancel (core_inj h first second eq)))
  have sub : D ⊆ C := fun a ha => by simpa [zero] using inc a ha
  have contains : C ⊆ D := (core_ok h).forces_stable (core_inj h) sub ⟨x,hx⟩
    (fun _ hz => p.closed hz)
  exact ⟨zero,Subset.antisymm sub contains⟩

/-- A nonzero common subgroup element is represented by a nonempty
proper subset of the second cycle. Its rotations have identical
outside restrictions, forcing the second cycle into the first. -/
theorem cycles_meet [NeZero M] (h : Stable A C) (hg : g ∈ C)
    (p : Stable D D) (hy : y ∈ D) (large : 2 ≤ D.card)
    (within : ∀ a ∈ D, a+v ∈ A) (nz : z ≠ 0)
    (hc : z ∈ AddSubgroup.zmultiples g) (hd : z ∈ AddSubgroup.zmultiples y) :
    v = 0 ∧ D = C := by
  obtain ⟨S,ss,miss,total⟩ := core_full p hy hd
  have mem : S.Nonempty := by
    by_contra! empty
    rw [empty] at total
    exact nz (by simpa using total.symm)
  exact included_cycles h p large (all_inside h hg p ss mem miss within (total.symm ▸ hc))

end
#print axioms cycles_meet
end FormalOptimum
