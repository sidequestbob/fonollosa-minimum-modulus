import FormalCuts.Words

namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

def baseVals (A : Finset G) (a : G) : Finset (G × ℕ) :=
  (A.erase a).powerset.image fun S => wordVal S.val

def unusedStamps (A : Finset G) (a : G) : Finset (G × ℕ) :=
  (stamps A).filter fun z => ¬ Used A a z

def offset (a : G) (z : G × ℕ) : G := z.1 - z.2 • a

lemma baseVals_size (hv : UniqueSums A) (ha : a ∈ A) :
    (baseVals A a).card = 2^(A.card-1) := by
  unfold baseVals
  rw [card_image_of_injOn, card_powerset, card_erase_of_mem ha]
  intro S hs T ht e
  exact same_subset hv ((mem_powerset.mp hs).trans (erase_subset a A))
    ((mem_powerset.mp ht).trans (erase_subset a A)) e

lemma baseVals_disjoint (hv : UniqueSums A) (a : G) :
    Disjoint (baseVals A a) (unusedStamps A a) := by
  refine disjoint_left.mpr ?_
  intro z hz h
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hz
  obtain ⟨T,ht,b,hb,e⟩ := mem_stamps.mp (mem_filter.mp h).1
  exact stamp_not_subset hv ht hb
    (val_le_iff.mpr ((mem_powerset.mp hs).trans (erase_subset a A))) e.symm

lemma unused_union (hv : UniqueSums A) (ha : a ∈ A)
    (hz : z ∈ baseVals A a ∪ unusedStamps A a) :
    (∃ w, Supported A w ∧ wordVal w = z) ∧ ¬ Used A a z := by
  rcases mem_union.mp hz with hb | hu
  · obtain ⟨S,hs,rfl⟩ := mem_image.mp hb
    have hs' := mem_powerset.mp hs
    have sub := hs'.trans (erase_subset a A)
    refine ⟨⟨S.val, Supported.of_sub sub,rfl⟩, ?_⟩
    rintro ⟨w,hw,h⟩
    have eq := hv (val_le_iff.mpr sub) (hw.cons ha) h.symm
    have am : a ∈ S.val := by rw [eq]; exact Multiset.mem_cons_self ..
    exact notMem_erase a A (hs' am)
  · obtain ⟨hz',hu⟩ := mem_filter.mp hu
    obtain ⟨S,hs,b,hb,rfl⟩ := mem_stamps.mp hz'
    exact ⟨stamp_represented hs hb,hu⟩

lemma offset_pad (ha : a ∈ A) {x y : G × ℕ} (e : offset a x = offset a y)
    (hw : ∃ w, Supported A w ∧ wordVal w = x) (lt : x.2 < y.2) : Used A a y := by
  obtain ⟨w,hw,rfl⟩ := hw
  change w.card < y.2 at lt
  have hw' : Supported A (Multiset.replicate (y.2-w.card) a) := by
    intro b hb
    rw [(Multiset.mem_replicate.mp hb).2]
    exact ha
  have mem : a ∈ w + Multiset.replicate (y.2-w.card) a :=
    Multiset.mem_add.mpr (.inr (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩))
  have eq : wordVal (w + Multiset.replicate (y.2-w.card) a) = y := by
    ext
    · change w.sum - w.card • a = y.1 - y.2 • a at e
      change (w + _).sum = y.1
      have hs := congrArg (fun k : ℕ => k • a) (Nat.sub_add_cancel lt.le)
      simp only [add_nsmul] at hs
      rw [Multiset.sum_add, Multiset.sum_replicate, eq_sub_of_add_eq hs]
      rw [← sub_add_cancel y.1 (y.2 • a), ← e]
      abel
    · simp [wordVal, Nat.add_sub_of_le lt.le]
  exact eq ▸ used_of_mem (hw.add hw') mem

theorem offset_injective (hv : UniqueSums A) (ha : a ∈ A) :
    Set.InjOn (offset a) ↑(baseVals A a ∪ unusedStamps A a) := by
  intro x hx y hy e
  have px := unused_union hv ha hx
  have py := unused_union hv ha hy
  rcases lt_trichotomy x.2 y.2 with lt | eq | gt
  · exact (py.2 (offset_pad ha e px.1 lt)).elim
  · unfold offset at e
    rw [eq] at e
    exact Prod.ext (sub_left_inj.mp e) eq
  · exact (px.2 (offset_pad ha e.symm py.1 gt)).elim

theorem capacity [Fintype G] (hv : UniqueSums A) (ha : a ∈ A) :
    2^(A.card-1) + (unusedStamps A a).card ≤ Fintype.card G := by
  have h := card_le_univ ((baseVals A a ∪ unusedStamps A a).image (offset a))
  rwa [card_image_of_injOn (offset_injective hv ha), card_union_of_disjoint
    (baseVals_disjoint hv a), baseVals_size hv ha] at h

end
#print axioms capacity
end FormalCuts
