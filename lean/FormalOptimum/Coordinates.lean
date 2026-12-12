import FormalOptimum.TwoCycles
import FormalOptimum.Rotation
import FormalOptimum.CosetSize

/-! Pass between actual labels and coordinates relative to the center. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

open Orbit Deletion
variable {C D S T : Finset (ZMod M)} {g x y z : ZMod M}


def atCenter (A : Finset (ZMod M)) (c : ZMod M) (S : Finset (ZMod M)) : Prop :=
  S ⊆ A ∧ 2 ≤ S.card ∧ S.image (fun x => x+x-c) = S

def place (c : ZMod M) (C : Finset (ZMod M)) := C.image (fun z => z+c)

lemma place_moved (v : ZMod M) (S : Finset (ZMod M)) : place v (moved v S) = S := by
  unfold place moved
  rw [image_image]
  simp [Function.comp_def]

lemma moved_place (v : ZMod M) (S : Finset (ZMod M)) : moved v (place v S) = S := by
  unfold place moved
  rw [image_image]
  simp [Function.comp_def]

lemma moved_size (v : ZMod M) (S : Finset (ZMod M)) : (moved v S).card = S.card :=
  (moved_aff v S).card_eq.symm

lemma place_size (v : ZMod M) (S : Finset (ZMod M)) : (place v S).card = S.card := by
  rw [← moved_size v (place v S),moved_place]

lemma shift_center (hv : Valid A) (cy : atCenter A u S) : Centered A u (moved u S) := by
  obtain ⟨sub,large,stable⟩ := cy
  refine ⟨hv,by rw [moved_size]; exact large,?_,?_⟩
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    rw [sub_add_cancel]
    exact sub hz
  have e := congrArg (moved u) stable
  unfold moved at e ⊢
  rw [image_image] at e ⊢
  refine Eq.trans ?_ e
  congr 1
  funext z
  simp only [Function.comp_apply]
  abel

lemma unshift_center (h : Centered A u C) : atCenter A u (place u C) := by
  refine ⟨?_,by rw [place_size]; exact h.large,?_⟩
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact h.inside _ hz
  have e := congrArg (place u) h.cycle
  unfold place at e ⊢
  rw [image_image] at e ⊢
  refine Eq.trans ?_ e
  congr 1
  funext z
  simp only [Function.comp_apply]
  abel

lemma centers_or_coprime [NeZero M] (hv : Valid A) (h : atCenter A u S) (p : atCenter A v T) :
    (u = v ∧ S = T) ∨ Nat.Coprime S.card T.card := by
  have cases := same_or_coprime (shift_center hv h) (shift_center hv p)
  rw [moved_size,moved_size] at cases
  rcases cases with ⟨rfl,same⟩ | cop
  · exact Or.inl ⟨rfl,by rw [← place_moved u S,same,place_moved]⟩
  exact Or.inr cop

/-- A nonconstant affine map into A from a cycle must fix the center,
and its image is the very same cycle. -/
theorem affine_on_cycle [NeZero M] (hv : Valid A) (cy : atCenter A g S)
    (maps : ∀ a ∈ S, u*a+v ∈ A) (ne : ∃ a ∈ S, ∃ b ∈ S, u*a+v ≠ u*b+v) :
    u*g+v = g ∧ S.image (fun z => u*z+v) = S := by
  let C := moved g S
  let t := u*g+v-g
  have h : Centered A g C := shift_center hv cy
  have inner (x) (hx : x ∈ C) : x+g ∈ S := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rwa [sub_add_cancel]
  have sub (x) (hx : x ∈ C) : u*x+t ∈ moved g A :=
    mem_image.mpr ⟨_,maps _ (inner _ hx),by unfold t; ring⟩
  obtain ⟨a,ha,b,hb,diff⟩ := ne
  have one : u*(a-g) ≠ 0 ∨ u*(b-g) ≠ 0 := by
    by_contra! e
    exact diff (by linear_combination e.1 - e.2)
  have ex : ∃ z ∈ C, u*z ≠ 0 := by
    rcases one with a1 | b1
    · exact ⟨_,mem_image_of_mem _ ha,a1⟩
    · exact ⟨_,mem_image_of_mem _ hb,b1⟩
  obtain ⟨z,hz,nz⟩ := ex
  obtain ⟨zero,eq⟩ := ((affine_cycle_iff h.stable hz).mp sub).resolve_left (fun w => nz w.1)
  have fix : u*g+v = g := sub_eq_zero.mp zero
  refine ⟨fix,?_⟩
  have back : place g C = S := place_moved g S
  rw [← back]
  refine Eq.trans ?_ (congrArg (place g) eq)
  unfold place
  rw [image_image,image_image]
  congr 1
  funext x
  simp only [Function.comp_apply]
  linear_combination fix

end
#print axioms centers_or_coprime
#print axioms affine_on_cycle
end FormalOptimum
