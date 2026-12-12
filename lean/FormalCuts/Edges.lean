import FormalCuts.Words
import FormalCuts.Aggregate

namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

def edge (A S : Finset G) (b a : G) : Prop :=
  a ∈ pivots A (stamp S b)

/-- A second pivot cannot be in the first marked subset. -/
lemma internal_pivot (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S)
    (ha : a ∈ S) (e : edge A S b a) : b = a := by
  obtain ⟨_,T,ht,hat,eq⟩ := mem_filter.mp e
  by_contra hba
  have hex : a ::ₘ (S.erase a).val = S.val := by
    rw [erase_val, Multiset.cons_erase ha]
  have h : wordVal T.val = stamp (S.erase a) b := by
    apply add_right_cancel (b := (a,1))
    change stamp T a = _
    rw [eq, stamp, stamp, add_right_comm _ (b,1), ← val_cons_word a, hex]
  exact stamp_not_subset hv ((erase_subset a S).trans hs)
    (mem_erase.mpr ⟨hba,hb⟩) (val_le_iff.mpr ht) h

lemma edge_flip (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S)
    (e : edge A S b a) : edge A (A\S) a b := by
  obtain ⟨_,T,ht,hat,eq⟩ := mem_filter.mp e
  have hbt : b ∉ T := by
    intro hbt
    have e' : edge A T a b := by rw [edge, eq]; exact pivot_self hs hb
    exact (mem_sdiff.mp ha).2 (internal_pivot hv ht hat hbt e' ▸ hb)
  refine mem_filter.mpr ⟨hs hb, A\T, sdiff_subset, mem_sdiff.mpr ⟨hs hb,hbt⟩, ?_⟩
  apply add_right_cancel (b := wordVal S.val)
  unfold stamp
  rw [add_right_comm (wordVal (A\S).val), val_complement hs, add_assoc,
    add_comm (b,1), ← show wordVal T.val + (a,1) = wordVal S.val + (b,1) from eq,
    ← add_assoc, val_complement ht]

lemma edge_flip_iff (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S) :
    edge A S b a ↔ edge A (A\S) a b := by
  refine ⟨edge_flip hv hs hb ha, fun g => ?_⟩
  have hb' : b ∈ A\(A\S) := by rwa [Finset.sdiff_sdiff_eq_self hs]
  simpa only [Finset.sdiff_sdiff_eq_self hs] using edge_flip hv sdiff_subset ha hb' g

/-- Equation G1 at the row end. -/
lemma left_pivot_count (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) :
    (pivots A (stamp S b)).card = leftDeg A (edge A) S b + 1 := by
  unfold leftDeg
  have ei : (pivots A (stamp S b)).erase b = ((A\S).filter (edge A S b)) := by
    ext x
    rw [mem_erase,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨hne,hx⟩
      exact ⟨⟨(mem_filter.mp hx).1,fun h => hne (internal_pivot hv hs hb h hx).symm⟩,hx⟩
    · rintro ⟨⟨_,h⟩,hx⟩
      exact ⟨fun e => h (e.symm ▸ hb),hx⟩
  rw [← ei,card_erase_add_one (pivot_self hs hb)]

/-- Equation G1 at the column end. -/
lemma right_pivot_count (hv : UniqueSums A) (hs : S ⊆ A) (ha : a ∈ A\S) :
    (pivots A (stamp (A\S) a)).card = rightDeg (edge A) S a + 1 := by
  rw [left_pivot_count hv sdiff_subset ha, leftDeg,rightDeg,Finset.sdiff_sdiff_eq_self hs]
  congr 2
  exact filter_congr fun b hb => (edge_flip_iff hv hs hb ha).symm

/-- At a missing edge at least one opposite letter is unused. -/
lemma edge_of_used (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S)
    (ua : Used A a (stamp S b)) (ub : Used A b (stamp (A\S) a)) : edge A S b a := by
  obtain ⟨v,hvA,ev⟩ := ua
  obtain ⟨w,hwA,ew⟩ := ub
  have eq : v + w = A.val := by
    symm
    apply hv le_rfl (hvA.add hwA)
    rw [val_add_word]
    apply add_right_cancel (b := ((a,1) + (b,1) : G × ℕ))
    rw [add_add_add_comm (wordVal v), ← val_cons_word, ← val_cons_word, ev,ew,
      stamp,stamp, add_add_add_comm (wordVal S.val), add_comm (wordVal S.val),
      val_complement hs, add_comm (a,1)]
  have hvle : v ≤ A.val := eq ▸ Multiset.le_add_right v w
  have hnodup := Multiset.nodup_of_le hvle A.nodup
  have ha' := (mem_sdiff.mp ha).1
  have hav : a ∈ v := by
    by_contra h
    have hc : a ::ₘ v ≤ A.val := (Multiset.le_iff_subset
      (Multiset.nodup_cons.mpr ⟨h,hnodup⟩)).mpr fun x hx => hvA.cons ha' x hx
    exact stamp_not_subset hv hs hb hc ev
  exact mem_filter.mpr ⟨ha', ⟨v,hnodup⟩, val_le_iff.mp hvle, hav, (val_cons_word ..).symm.trans ev⟩

end
#print axioms edge_of_used
end FormalCuts
