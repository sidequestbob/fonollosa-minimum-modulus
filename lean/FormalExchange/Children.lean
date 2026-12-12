import FormalExchange.Slope
import FormalExchange.Torsion

/-! Helper assignments and the two children of a proper match in E8. -/
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

abbrev Pair (M : ℕ) := ZMod M × ZMod M

def eligible (A : Finset (ZMod M)) : Finset (Pair M) :=
  classPairs A 0 1 ∪ classPairs A 1 1

def marked (A : Finset (ZMod M)) : Finset (Pair M) :=
  (classPairs A 0 1).filter (fun p => (rankRows A p.1 p.2 2).Nonempty)

def active (A : Finset (ZMod M)) (p : Pair M) : Prop :=
  (helpers A p.1 p.2).Nonempty

def children (A : Finset (ZMod M)) : Finset (Pair M) := (eligible A).filter (active A)
def contributing (A : Finset (ZMod M)) : Finset (Pair M) := (marked A).filter (active A)

structure Kin (A : Finset (ZMod M)) (p q : Pair M) : Prop where
  left : p ∈ ordered A
  right : q ∈ ordered A
  parent : ProperRow A p.1 q.1 {q.2} {p.2}

variable {p q r : Pair M}

lemma Kin.symm (h : Kin A p q) : Kin A q p := ⟨h.right,h.left,h.parent.symm⟩

lemma Kin.helper (h : Kin A p q) : q.2 ∈ helpers A p.1 p.2 := by
  obtain ⟨hb,ha⟩ := mem_ordered.mp h.left
  obtain ⟨hc,hu⟩ := mem_ordered.mp h.right
  have ne : q.1 ≠ p.1 := by
    intro e
    have g := single_eq h.parent
    rw [e] at g
    exact (single_data h.parent).2.2.2.2.2.2 (add_left_cancel g)
  exact helper_iff.mpr ⟨q.1,mem_erase.mpr ⟨ne,hc⟩,h.parent⟩

lemma Kin.input (h : Kin A p q) : q.1 ∈ A.erase p.1 := by
  have g := single_eq h.parent
  refine mem_erase.mpr ⟨?_,(mem_ordered.mp h.right).1⟩
  intro e
  rw [e] at g
  exact (single_data h.parent).2.2.2.2.2.2 (add_left_cancel g)

lemma eligible_iff :
    p ∈ eligible A ↔ p ∈ ordered A ∧ (matchType A p.1 p.2 = 0 ∨ matchType A p.1 p.2 = 1) ∧
      helpTag A p.1 p.2 = 1 := by
  simp only [eligible,mem_union,classPairs,mem_filter,classTag,Prod.mk.injEq]
  tauto

lemma contributing_iff :
    p ∈ contributing A ↔ p ∈ ordered A ∧ matched A p.1 p.2 ∧
      helpTag A p.1 p.2 = 1 ∧ (rankRows A p.1 p.2 2).Nonempty ∧ active A p := by
  simp only [contributing,marked,classPairs,mem_filter,classTag,Prod.mk.injEq,matchType_zero,and_assoc]

lemma contributing_sub : contributing A ⊆ children A := by
  intro p hp
  obtain ⟨hp,m,j,_,g⟩ := contributing_iff.mp hp
  exact mem_filter.mpr ⟨eligible_iff.mpr ⟨hp,.inl (matchType_zero.mpr m),j⟩,g⟩

lemma child_helpers (hp : p ∈ children A) : (helpers A p.1 p.2).card = 1 := by
  obtain ⟨h,a⟩ := mem_filter.mp hp
  have k := (eligible_iff.mp h).2.2
  rcases tag_positive k le_rfl with ⟨e,_⟩|⟨_,e⟩
  · exact e
  · exact (Finset.Nonempty.ne_empty a e).elim

lemma Kin.unique (board : Board A) (hp : p ∈ children A) (h : Kin A p q) (g : Kin A p r) : q = r := by
  have e : q.2 = r.2 := card_le_one.mp (child_helpers hp).le _ h.helper _ g.helper
  have hp' := h.parent
  rw [e] at hp'
  exact Prod.ext (helper_unique board (mem_ordered.mp h.right).1 (mem_ordered.mp g.right).1
    hp' g.parent) e

lemma Kin.get_match (h : Kin A p q) (hv : Research.Modulus.Valid A) (m : matched A p.1 p.2) :
    ∃ v, ProperRow A p.1 p.2 {v} {q.2} := by
  obtain ⟨v,u,g⟩ := m
  have e := mem_singleton.mp (helper_forced hv g h.helper)
  exact ⟨v,e.symm ▸ g⟩

lemma Kin.other_match (h : Kin A p q) (k : ProperRow A p.1 p.2 {v} {q.2}) :
    FullRow A q.1 q.2 {v} {p.2} := by
  obtain ⟨hv,_,_,_,_,_,_⟩ := single_data k
  obtain ⟨_,ha,_,_,_,_,_⟩ := single_data h.parent
  have ne : v ≠ p.2 := (single_data k).2.2.2.1
  refine ⟨singleton_subset_iff.mpr hv,singleton_subset_iff.mpr ha,by simp [ne],
    dblStamp_iff.mpr ⟨by simp,?_⟩⟩
  simp only [singleton_val,Multiset.sum_singleton]
  linear_combination single_eq k - single_eq h.parent

lemma Kin.sibling (board : Board A) (six : SixBound A)
    (h : Kin A p q) (m : matched A p.1 p.2) : q ∈ children A := by
  obtain ⟨hc,hu⟩ := mem_ordered.mp h.right
  obtain ⟨v,k⟩ := h.get_match board.valid m
  have g := h.other_match k
  have ua : q.2 ≠ p.2 := (single_data h.parent).2.2.2.2.2.2
  have t := single_type_match board hc (mem_erase.mp hu).2 g (card_singleton v)
  have mt : matchType A q.1 q.2 = 0 ∨ matchType A q.1 q.2 = 1 := by
    rw [t]
    simp [rowType,ua]
    tauto
  have nonneg : 0 ≤ helpTag A q.1 q.2 := by
    rcases mt with e|e
    · exact (tag_matched board.valid (matchType_zero.mp e)).1
    · exact (tag_type_one board six hc hu e).1
  have he : helpers A q.1 q.2 ⊆ {p.2} := full_forces board.valid g (by simp [ua])
  have he' : helpers A q.1 q.2 = {p.2} :=
    Subset.antisymm he (singleton_subset_iff.mpr h.symm.helper)
  have activeq : active A q := ⟨_,h.symm.helper⟩
  have ej : helpTag A q.1 q.2 = 1 := by
    have no : helpers A q.2 q.1 = ∅ := by
      by_contra! hne
      simp [helpTag,hne,show (helpers A q.1 q.2).Nonempty from activeq] at nonneg
    simp [helpTag,helpCount,no,he']
  exact mem_filter.mpr ⟨eligible_iff.mpr ⟨h.right,mt,ej⟩,activeq⟩

lemma has_sibling (board : Board A) (six : SixBound A) (hp : p ∈ contributing A) :
    ∃ q ∈ children A, Kin A p q := by
  obtain ⟨hp,m,_,_,u,hu⟩ := contributing_iff.mp hp
  obtain ⟨c,hc,g⟩ := helper_iff.mp hu
  obtain ⟨huA,_,_,ne,_,_,_⟩ := single_data g
  have h : Kin A p (c,u) := ⟨hp,mem_ordered.mpr ⟨(mem_erase.mp hc).2,
    mem_erase.mpr ⟨ne,huA⟩⟩,g⟩
  exact ⟨(c,u),h.sibling board six m,h⟩

end
end FormalExchange
