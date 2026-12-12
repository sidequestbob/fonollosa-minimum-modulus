import FormalReduction.Length
import FormalReduction.Swaps

/-!
Partial translation by the double of a label outside the board and
away from zero. Only its restriction to D has any prescribed action.
-/

namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)}
    {b i j : ZMod N} {S T R : Cube A}
    {D : Finset (Cube A)} {f : Cube A → Cube A}

structure Returns (A C : Finset (ZMod N)) (b : ZMod N)
    (D : Finset (Cube A)) (f : Cube A → Cube A) : Prop extends Stable A C where
  label : b ∈ A
  absent : b+b ∉ A
  nonzero : b+b ≠ 0
  before : D ⊆ kept A C
  after : ∀ S ∈ D, f S ∈ kept A C
  step : ∀ S ∈ D, target (f S) = target S + (b+b)
  holes : (kept A C \ D).card + (kept A C).card ≤ N

theorem Stable.returns [NeZero N] (h : Stable A C)
    (label : b ∈ A) (absent : b+b ∉ A) (nz : b+b ≠ 0) :
    ∃ (D : Finset (Cube A)) (f : Cube A → Cube A), Returns A C b D f := by
  classical
  let K := kept A C
  let B := K.image target
  let shift (S : Cube A) := target S + (b+b)
  let D := K.filter fun S => shift S ∈ B
  have before : D ⊆ K := filter_subset _ _
  have ok : ∀ S ∈ D, ∃ T ∈ K, target T = shift S :=
    fun _ hs => mem_image.mp (mem_filter.mp hs).2
  have : Nonempty (Cube A) := ⟨⟨∅,mem_powerset.mpr (empty_subset _)⟩⟩
  choose! f after step using ok
  refine ⟨D,f,h,label,absent,nz,before,after,step,?_⟩
  have count : (K \ D).card ≤ (univ \ B).card := by
    apply card_le_card_of_injOn shift
    · intro S hs
      obtain ⟨old,no⟩ := mem_sdiff.mp hs
      exact mem_sdiff.mpr ⟨mem_univ _,fun e => no (mem_filter.mpr ⟨old,e⟩)⟩
    · intro S hs T ht eq
      exact h.inj (mem_sdiff.mp hs).1 (mem_sdiff.mp ht).1 (add_right_cancel eq)
  have size : B.card = K.card := card_image_of_injOn h.inj
  have total := card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ,ZMod.card,size] at total
  exact (Nat.add_le_add_right count K.card).trans total.le

theorem Returns.delta (t : Returns A C b D f) (hs : S ∈ D) :
    (f S).val.val.sum - S.val.val.sum = b+b := by
  change target (f S) - target S = b+b
  rw [t.step S hs]
  abel

theorem Returns.gain_le (t : Returns A C b D f) (hs : S ∈ D) :
    gain f S ≤ 1 := by
  by_contra! h
  unfold gain at h
  let w := b ::ₘ b ::ₘ S.val.val
  have inside : ∀ x ∈ w, x ∈ A := by
    intro x hx
    simp only [w,Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact t.label
    · exact t.label
    · exact Deletion.subset S hx
  have eq := t.unique (t.after S hs) inside
    (by simp only [w,Multiset.card_cons,card_val]; omega)
    (by rw [t.step S hs]; unfold w target; rw [Multiset.sum_cons,Multiset.sum_cons]; abel)
  have nd : w.Nodup := eq.symm ▸ (f S).val.nodup
  simp [w] at nd

theorem Returns.pos (t : Returns A C b D f) (hs : S ∈ D) : 0 < p f S := by
  by_contra! h
  have none : removed f S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have size := added_card f S
  have le := t.gain_le hs
  have delta := (difference f S).trans (t.delta hs)
  rw [none,empty_val,Multiset.sum_zero,sub_zero] at delta
  by_cases zero : (added f S).card = 0
  · rw [card_eq_zero.mp zero,empty_val,Multiset.sum_zero] at delta
    exact t.nonzero delta.symm
  obtain ⟨x,e⟩ := card_eq_one.mp (show (added f S).card = 1 by omega)
  have mem : x ∈ A := Deletion.subset (f S)
    (mem_sdiff.mp (show x ∈ added f S by rw [e]; simp)).1
  have eq : x = b+b := by simpa [e] using delta
  exact t.absent (eq ▸ mem)

theorem Returns.receiver_kept (t : Returns A C b D f) (hs : S ∈ D)
    (h : Sends f R S i) : R ∈ kept A C := by
  apply kept_down (t.before hs)
  rw [h.source]
  exact subset_insert _ _

/-- A defined receiver must move to strictly higher gain. -/
theorem Returns.receiver_higher (t : Returns A C b D f) (hs : S ∈ D)
    (hr : R ∈ D) (h : Sends f R S i) : gain f S < gain f R := by
  by_contra! le
  let w := i ::ₘ (f R).val.val
  have inside : ∀ x ∈ w, x ∈ A := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact h.mem
    · exact Deletion.subset (f R) hx
  have len : w.card ≤ (f S).val.card := by
    unfold gain at le
    rw [h.size] at le
    simp only [w,Multiset.card_cons,card_val]
    omega
  have sum : w.sum = target (f S) := by
    rw [t.step S hs,show w.sum = i + target (f R) from Multiset.sum_cons ..,t.step R hr]
    unfold target
    rw [h.eq,Multiset.sum_cons]
    abel
  have eq := t.unique (t.after S hs) inside len sum
  exact h.absent (show i ∈ (f S).val.val by rw [← eq]; exact Multiset.mem_cons_self ..)

/-- Both gain and displacement agree. An extra sibling index is
therefore forced by the equal-length word comparison, regardless
of whether the enlarged mask is kept. -/
theorem Returns.sibling (t : Returns A C b D f)
    (hs : S ∈ D) (ht : T ∈ D) (h : Sends f R S i) (h' : Sends f R T j)
    (ne : S ≠ T) (same : gain f S = gain f T) : j ∈ (f S).val := by
  by_contra no
  let v := j ::ₘ (f S).val.val
  let w := i ::ₘ (f T).val.val
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset (Multiset.nodup_cons.mpr ⟨no,(f S).val.nodup⟩)).mpr
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact h'.mem
    · exact Deletion.subset _ hx
  have inside : ∀ x ∈ w, x ∈ A := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact h.mem
    · exact Deletion.subset _ hx
  have len : w.card = v.card := by
    unfold gain at same
    rw [h.size,h'.size] at same
    simp only [w,v,Multiset.card_cons,card_val]
    omega
  have sum : w.sum = v.sum := by
    rw [Multiset.sum_cons,Multiset.sum_cons]
    change i + target (f T) = j + target (f S)
    rw [t.step T ht,t.step S hs]
    unfold target
    rw [h.eq,h'.eq,Multiset.sum_cons,Multiset.sum_cons]
    abel
  have eq := subword_eq_of_valid t.valid sub inside len sum
  have mem : i ∈ v := by rw [← eq]; exact Multiset.mem_cons_self ..
  exact h.absent ((Multiset.mem_cons.mp mem).resolve_left (h.ne h' ne))

theorem Returns.drift [NeZero N] (t : Returns A C b D f) :
    -2 * ((N : ℤ)-D.card) ≤ ∑ S ∈ D, gain f S := by
  have inj := t.inj.mono (show (↑D : Set (Cube A)) ⊆ ↑(kept A C) from fun _ hs => t.before hs)
  have le := partial_drift t.label (D.image target)
  rw [sum_image inj,card_image_of_injOn inj] at le
  apply le.trans
  apply le_of_eq
  apply sum_congr rfl
  intro S hs
  rw [increment,← t.step S hs,t.distance_eq (t.after _ hs),t.distance_eq (t.before hs)]
  rfl

end Research.Modulus.Orbit
