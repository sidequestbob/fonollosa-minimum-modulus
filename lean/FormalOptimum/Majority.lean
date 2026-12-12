import FormalOptimum.Rigidity

/-! A doubling-stable subset large enough to force a unique center of symmetry. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}


variable {C : Finset (ZMod M)}

/-- Any affine symmetry fixes the center of a stable subsystem of size
at least (|A|+2)/2. Translate the center to zero first. -/
theorem center_rigid (ok : Valid A) (sub : C ⊆ A)
    (size : A.card+2 ≤ 2*C.card) (stable : C.image (fun x => x+x) = C)
    (unit : IsUnit u) (symmetry : A.image (fun x => u*x+v) = A) :
    v = 0 := by
  let f (z : ZMod M) := u*z+v
  have within : C.image f ⊆ A := (image_subset_image sub).trans symmetry.subset
  have bound := card_le_card (union_subset sub within)
  have size' := card_union_add_card_inter C (C.image f)
  rw [card_image_of_injective _ (affine_injective unit v)] at size'
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (C ∩ C.image f).card by omega)
  obtain ⟨xc,xf⟩ := mem_inter.mp hx
  obtain ⟨yc,yf⟩ := mem_inter.mp hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp xf
  obtain ⟨q,hq,rfl⟩ := mem_image.mp yf
  have closed (z) (hz : z ∈ C) : z+z ∈ C :=
    stable ▸ mem_image_of_mem (fun z => z+z) hz
  have inject : DoubleInj C := card_image_iff.mp (by rw [stable])
  apply fixes_zero ok unit
    (within (mem_image_of_mem f (closed _ hp)))
    (within (mem_image_of_mem f (closed _ hq)))
    (sub (closed _ xc)) (sub (closed _ yc))
  intro e
  exact ne (congrArg f (inject hp hq (inject (closed _ hp) (closed _ hq) e)))

lemma insert_stable_inj {t : ZMod M} (order : t+t = 0)
    (stable : C.image (fun x => x+x) = C) (nz : 0 ∉ C) : DoubleInj (insert t C) := by
  have closed (z) (hz : z ∈ C) : z+z ∈ C :=
    stable ▸ mem_image_of_mem (fun z => z+z) hz
  have inj : DoubleInj C := card_image_iff.mp (by rw [stable])
  intro x hx y hy e
  change x+x = y+y at e
  rcases mem_insert.mp hx with rfl | xc <;> rcases mem_insert.mp hy with rfl | yc
  · rfl
  · exact (nz ((e.symm.trans order) ▸ closed _ yc)).elim
  · exact (nz ((e.trans order) ▸ closed _ xc)).elim
  · exact inj xc yc e

end
#print axioms center_rigid
end FormalOptimum
