import FormalOptimum.AllCycles
import FormalOptimum.Coordinates

/-!
# Doubling cycles for arbitrary positive moduli

The cycle is expressed in the original coordinates. Its center is the
fixed point of the map x ↦ 2x−c. No majority condition is required.
-/

namespace Fonollosa
open Finset Research.Modulus FormalOptimum

variable {M n j : ℕ} {A S T : Finset (ZMod M)} {u v c d : ZMod M}

def Cycle (A : Finset (ZMod M)) (c : ZMod M) (S : Finset (ZMod M)) : Prop :=
  S ⊆ A ∧ 2 ≤ S.card ∧ S.image (fun z => z+z-c) = S

/-- At every modulus, any two different cycles have coprime lengths. -/
theorem cycles_coprime (pos : 0 < M) (ok : Valid A)
    (one : Cycle A c S) (two : Cycle A d T) :
    (c = d ∧ S = T) ∨ Nat.Coprime S.card T.card := by
  let _ : NeZero M := ⟨pos.ne'⟩
  exact centers_or_coprime ok one two

/-- A nonconstant affine image of a cycle inside the set is exactly
that cycle, with its center fixed. The multiplier can be a nonunit. -/
theorem cycle_affine (pos : 0 < M) (ok : Valid A) (cy : Cycle A c S)
    (maps : ∀ a ∈ S, u*a+v ∈ A) (ne : ∃ a ∈ S, ∃ b ∈ S, u*a+v ≠ u*b+v) :
    u*c+v = c ∧ S.image (fun z => u*z+v) = S := by
  let _ : NeZero M := ⟨pos.ne'⟩
  exact affine_on_cycle ok cy maps ne

/-- Distinct subset sums of the remaining labels modulo the cycle subgroup
after subtracting the given center from every label. -/
theorem cycle_spacing (pos : 0 < M) (ok : Valid A) (cy : Cycle A c S)
    {g : ZMod M} (hg : g ∈ S) {X Y : Finset (ZMod M)}
    (left : X ⊆ A \ S) (right : Y ⊆ A \ S)
    (same : (∑ x ∈ X, (x-c)) - (∑ y ∈ Y, (y-c)) ∈ AddSubgroup.zmultiples (g-c)) :
    X = Y := by
  let _ : NeZero M := ⟨pos.ne'⟩
  have move {R : Finset (ZMod M)} (sub : R ⊆ A \ S) :
      moved c R ⊆ moved c A \ moved c S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨ya,out⟩ := mem_sdiff.mp (sub hy)
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ ya,?_⟩
    intro inside
    obtain ⟨z,hz,eq⟩ := mem_image.mp inside
    exact out ((sub_left_inj.mp eq) ▸ hz)
  have total (R : Finset (ZMod M)) :
      (moved c R).val.sum = ∑ x ∈ R, (x-c) := by
    rw [FormalOptimum.sum_id,moved,sum_image]
    intro x _ y _ e
    exact sub_left_inj.mp e
  have h := (shift_center ok cy).stable
  have diff := outside_distinct h (show g-c ∈ moved c S from mem_image_of_mem _ hg)
    (move left) (move right) (by rwa [total,total])
  rw [← place_moved c X,diff,place_moved]

/-- Every cycle forces both a divisibility law and a lower bound. -/
theorem cycle_bound (pos : 0 < M) (ok : Valid A) (cy : Cycle A c S) :
    (2^S.card-1) ∣ M ∧ (2^S.card-1)*2^(A.card-S.card) ≤ M := by
  let _ : NeZero M := ⟨pos.ne'⟩
  have h := shift_center ok cy
  have bound := coset_bound h.stable h.some_label
  rwa [card_sdiff_of_subset h.stable.sub,moved_size,moved_size] at bound

/-- A unique nontrivial cycle at every order below 2^n, excluding M = 2.
At the two small exceptional orders the cycle may be shorter. -/
theorem unique_cycle (hn : 2 ≤ n) (lt : 2 < M) (short : M < 2^n)
    (size : A.card = n) (ok : Valid A) :
    ∃! p : ZMod M × Finset (ZMod M), Cycle A p.1 p.2 := by
  obtain ⟨j,eq,small⟩ := (FormalOptimum.spectrum hn (by omega) short).mp ⟨A,size,ok⟩
  obtain ⟨c,C,cycle,_,unique⟩ := cycle_uniform hn lt eq small size ok
  refine ⟨(c,place c C),unshift_center cycle,?_⟩
  rintro ⟨v,T⟩ cond
  obtain ⟨e,he⟩ := unique _ _ (shift_center ok (show atCenter A v T from cond))
  subst v
  exact Prod.ext rfl (by rw [← he,place_moved])

theorem cycle_length (hn : 2 ≤ n) (lt : 2 < M) (eq : M+2^j = 2^n) (small : 2^j ≤ n)
    (size : A.card = n) (ok : Valid A) (cy : Cycle A c S) :
    S.card = n-j ∨ (S.card = 2 ∧ ((n = 4 ∧ M = 15) ∨ (n = 5 ∧ M = 30))) := by
  obtain ⟨d,C,_,len,unique⟩ := cycle_uniform hn lt eq small size ok
  obtain ⟨_,he⟩ := unique _ _ (shift_center ok cy)
  rw [← he,moved_size] at len
  rcases len with full | ⟨two,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact Or.inl full
  · exact Or.inr ⟨two,Or.inl ⟨rfl,by omega⟩⟩
  · exact Or.inr ⟨two,Or.inr ⟨rfl,by omega⟩⟩

#print axioms cycles_coprime
#print axioms cycle_affine
#print axioms cycle_spacing
#print axioms cycle_bound
#print axioms unique_cycle
#print axioms cycle_length
end Fonollosa
