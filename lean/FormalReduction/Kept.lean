import FormalReduction.Deletion
import FormalReduction.Terminal

/-!
A doubling-stable subset supplies arbitrarily long payments for
each of its labels, with a repetition at every length above one.
Masks omitting at least one such label are therefore shortest and
unique among all words of at most the same length.
-/

namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)} {x : ZMod N}

structure Stable (A C : Finset (ZMod N)) : Prop where
  valid : Valid A
  sub : C ⊆ A
  cycle : C.image (fun x => x+x) = C

theorem Stable.closed (h : Stable A C) (hx : x ∈ C) : x+x ∈ C :=
  h.cycle ▸ mem_image_of_mem (fun z => z+z) hx

theorem Stable.zero_sum (h : Stable A C) : C.val.sum = 0 := by
  have e := affine_cycle_sum (c := 0) (D := C) (by simpa using h.cycle)
  simpa only [smul_zero] using e

theorem Stable.payment (h : Stable A C) (hx : x ∈ C) (k : ℕ) :
    ∃ w : Multiset (ZMod N), (∀ y ∈ w, y ∈ C) ∧ w.card = k+1 ∧ w.sum = x ∧
      (k = 0 → w = {x}) ∧ (0 < k → ¬ w.Nodup) := by
  induction k generalizing x with
  | zero => exact ⟨{x},by simpa,by simp,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show x ∈ C.image (fun z => z+z) by rwa [h.cycle])
    obtain ⟨w,inside,len,sum,one,many⟩ := ih hy
    refine ⟨y ::ₘ w,?_,by rw [Multiset.card_cons,len],by rw [Multiset.sum_cons,sum],by simp,?_⟩
    · intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact inside z hz
    · intro _ nd
      obtain ⟨absent,distinct⟩ := Multiset.nodup_cons.mp nd
      by_cases zero : k = 0
      · exact absent (by rw [one zero]; simp)
      · exact many (by omega) distinct

def kept (A C : Finset (ZMod N)) : Finset (Cube A) :=
  univ.filter (fun S => ¬ C ⊆ S.val)

def target (S : Cube A) : ZMod N := S.val.val.sum

variable {S T : Cube A}

theorem mem_kept : S ∈ kept A C ↔ ¬ C ⊆ S.val := by simp [kept]

theorem kept_down (hs : S ∈ kept A C) (less : T.val ⊆ S.val) : T ∈ kept A C :=
  mem_kept.mpr (fun sub => mem_kept.mp hs (sub.trans less))

theorem Stable.unique (h : Stable A C) (hs : S ∈ kept A C)
    {w : Multiset (ZMod N)} (inside : ∀ x ∈ w, x ∈ A)
    (len : w.card ≤ S.val.card) (sum : w.sum = target S) : w = S.val.val := by
  obtain ⟨z,hz,miss⟩ := not_subset.mp (mem_kept.mp hs)
  let k := S.val.card - w.card
  obtain ⟨v,pay,n,total,one,repeated⟩ := h.payment hz k
  let old := z ::ₘ S.val.val
  have nd : old.Nodup := Multiset.nodup_cons.mpr ⟨miss,S.val.nodup⟩
  have sub : old ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact h.sub hz
    · exact Deletion.subset S hx
  have support : ∀ x ∈ v+w, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact h.sub (pay x hx)
    · exact inside x hx
  have eq := subword_eq_of_valid h.valid sub support
    (by rw [Multiset.card_add,n,Multiset.card_cons,card_val]; unfold k; omega)
    (by rw [Multiset.sum_add,sum,total,Multiset.sum_cons]; rfl)
  have zero : k = 0 := by
    by_contra! big
    have nd' : (v+w).Nodup := eq.symm ▸ nd
    exact repeated (by omega) (Multiset.nodup_add.mp nd').1
  rw [one zero,Multiset.singleton_add] at eq
  exact (Multiset.cons_inj_right z).mp eq

theorem Stable.inj (h : Stable A C) : Set.InjOn (target (A := A)) ↑(kept A C) := by
  intro S hs T ht eq
  apply Subtype.ext
  apply Finset.val_inj.mp
  rcases le_total S.val.card T.val.card with le | le
  · exact h.unique ht (fun _ hx => Deletion.subset S hx) le eq
  · exact (h.unique hs (fun _ hx => Deletion.subset T hx) le eq.symm).symm

/-- At most one mask per exterior restriction contains the whole
stable set. A stable part of size four is sufficient for the bound. -/
theorem kept_count (sub : C ⊆ A) (large : 4 ≤ C.card) :
    15 * 2^A.card ≤ 16 * (kept A C).card := by
  let bad := (univ : Finset (Cube A)) \ kept A C
  have full (S : Cube A) (hs : S ∈ bad) : C ⊆ S.val := by
    exact not_not.mp (fun h => (mem_sdiff.mp hs).2 (mem_kept.mpr h))
  have small : bad.card ≤ (A \ C).powerset.card := by
    apply card_le_card_of_injOn (fun S => S.val \ C)
    · intro S _
      exact mem_powerset.mpr (sdiff_subset_sdiff (Deletion.subset S) (Subset.refl _))
    intro S hs T ht eq
    dsimp only at eq
    exact Subtype.ext (by
      rw [← sdiff_union_of_subset (full _ hs),← sdiff_union_of_subset (full _ ht),eq])
  rw [card_powerset] at small
  have b : 16 * bad.card ≤ 2^A.card := by
    rw [← card_sdiff_add_card_eq_card sub,pow_add,mul_comm (2^(A\C).card)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) large) small
  have partition := card_sdiff_add_card_eq_card (subset_univ (kept A C))
  rw [card_univ,Fintype.card_coe,card_powerset] at partition
  change bad.card + (kept A C).card = 2^A.card at partition
  omega

end Research.Modulus.Orbit
