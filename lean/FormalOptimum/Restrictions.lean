import FormalOptimum.Spacing

/-! A coset determines the restriction of a subset to the outside of a stable cycle. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

open Orbit Deletion
variable {C D S T : Finset (ZMod M)} {g x y z : ZMod M}

lemma sum_id (F : Finset (ZMod M)) : F.val.sum = ∑ x ∈ F, x := by
  change _ = (F.val.map id).sum
  rw [Multiset.map_id]

lemma outside_change (h : Stable A C) (hg : g ∈ C) (S : Finset (ZMod M)) :
    S.val.sum - (S \ C).val.sum ∈ AddSubgroup.zmultiples g := by
  have inside : (S ∩ C).val.sum ∈ AddSubgroup.zmultiples g :=
    (AddSubgroup.zmultiples g).multiset_sum_mem _ (fun _ hx =>
      core_mem h hg (mem_inter.mp hx).2)
  have change : (S \ C).val.sum + (S ∩ C).val.sum = S.val.sum := by
    rw [sum_id,sum_id,sum_id]
    have d : Disjoint (S \ C) (S ∩ C) :=
      disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
    rw [← sum_union d,show S \ C ∪ (S ∩ C) = S by
      ext z; simp; tauto]
  rw [← change,add_sub_cancel_left]
  exact inside

lemma restriction [NeZero M] (h : Stable A C) (hg : g ∈ C)
    (ss : S ⊆ A) (ts : T ⊆ A)
    (eq : S.val.sum - T.val.sum ∈ AddSubgroup.zmultiples g) : S \ C = T \ C := by
  let H := AddSubgroup.zmultiples g
  apply outside_distinct h hg (sdiff_subset_sdiff ss (Subset.refl _))
    (sdiff_subset_sdiff ts (Subset.refl _))
  have mem := H.add_mem (H.sub_mem eq (outside_change h hg S)) (outside_change h hg T)
  convert mem using 1
  abel

def turned (v : ZMod M) (S : Finset (ZMod M)) (k : ℕ) :=
  S.image (fun a => Orbit.iterate a k + v)

lemma turned_sum (p : Stable D D) (ss : S ⊆ D) (k : ℕ) (v : ZMod M) :
    (turned v S k).val.sum = 2^k*S.val.sum + S.card • v := by
  have inj : Set.InjOn (fun a => Orbit.iterate a k + v) ↑S := by
    intro x hx y hy eq
    exact p.iter_inj (core_inj p) k (ss hx) (ss hy) (add_right_cancel eq)
  rw [sum_id,turned,sum_image inj,sum_add_distrib,sum_const,sum_id,Finset.mul_sum]
  rfl

lemma turned_sub (p : Stable D D) (ss : S ⊆ D)
    (within : ∀ a ∈ D, a+v ∈ A) (k : ℕ) : turned v S k ⊆ A := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact within _ (p.iter_mem (ss hx) _)

/-- Congruence modulo the first cycle is preserved as the second
cycle is rotated, even when the centers are different. -/
theorem turned_same [NeZero M] (h : Stable A C) (hg : g ∈ C)
    (p : Stable D D) (ss : S ⊆ D) (within : ∀ a ∈ D, a+v ∈ A)
    (eq : S.val.sum ∈ AddSubgroup.zmultiples g) (k l : ℕ) :
    turned v S k \ C = turned v S l \ C := by
  apply restriction h hg (turned_sub p ss within k) (turned_sub p ss within l)
  rw [turned_sum p ss,turned_sum p ss,add_sub_add_right_eq_sub]
  let H := AddSubgroup.zmultiples g
  simpa only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using
    H.sub_mem (H.nsmul_mem eq (2^k)) (H.nsmul_mem eq (2^l))

end
#print axioms restriction
#print axioms turned_same
end FormalOptimum
