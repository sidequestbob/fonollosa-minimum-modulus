import FormalCuts.Balance
import FormalRows.Small
import FormalRows.Imbalance

/-! Mass at one orientation with a nonempty helper set. -/
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

lemma proper_mass_swap (A : Finset (ZMod M)) (b a : ZMod M) :
    properMass A b a = properMass A a b := by
  refine sum_bij' (fun t _ => t.swap) (fun t _ => t.swap)
    (fun _ h => mem_proper.mpr (mem_proper.mp h).symm)
    (fun _ h => mem_proper.mpr (mem_proper.mp h).symm)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro i _
  simp [mass,add_comm]

lemma proper_rank_pos (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    (h : ProperRow A b a P Q) : 0 < P.card := by
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  by_contra! h'
  have he := h.eq
  rw [card_eq_zero.mp (by omega : P.card = 0),
    card_eq_zero.mp (by have := h.balanced; omega : Q.card = 0)] at he
  exact hne (board.double a ha b hb (by simpa using he.symm))

lemma unmatched_rank (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    (no : ¬ matched A b a) (h : ProperRow A b a P Q) : 2 ≤ P.card := by
  have hp := proper_rank_pos board hb ha h
  by_contra! lo
  obtain ⟨x,hx⟩ := card_eq_one.mp (by omega : P.card = 1)
  obtain ⟨y,hy⟩ := card_eq_one.mp (by have := h.balanced; omega : Q.card = 1)
  exact no ⟨x,y,hx ▸ hy ▸ h⟩

lemma proper_mass_third [NeZero M] (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    properMass A b a < 1/3 := by
  apply (proper_fixed A b a).balanced_strict board (fun _ hi => (mem_proper.mp hi).balanced)
  exact sub_ne_zero.mpr fun h => (mem_erase.mp ha).1
    (board.double a (mem_erase.mp ha).2 b hb h)

lemma helper_matched (hv : Research.Modulus.Valid A) (m : matched A b a)
    (hh : (helpers A b a).Nonempty) :
    properMass A b a = 1/4 ∧ (helpers A b a).card = 1 := by
  obtain ⟨x,y,h⟩ := m
  have hi : (({x},{y}) : Finset (ZMod M) × _) ∈ proper A b a := mem_proper.mpr h
  obtain ⟨u,hu⟩ := hh
  have he : helpers A b a = {y} := by
    refine Subset.antisymm (helper_forced hv h) (singleton_subset_iff.mpr ?_)
    exact (mem_singleton.mp (helper_forced hv h hu)) ▸ hu
  have ei : proper A b a = {({x},{y})} := by
    refine Subset.antisymm (fun j hj => mem_singleton.mpr ?_) (singleton_subset_iff.mpr hi)
    by_contra ne
    obtain ⟨v,hv',hy⟩ := proper_cross hv _ _ j hj _ hi ne
    have mem : v ∈ helpers A b a := by rw [he]; exact hy
    exact disjoint_left.mp (mem_proper.mp hj).disj hv'
      (helper_forced hv (mem_proper.mp hj) mem)
  rw [properMass,ei,he]
  norm_num [mass]

lemma strip_negative {ι : Type*} {s : Finset ι} {P Q : ι → Finset (ZMod M)}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (cross : Crossing s P Q)
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ Q i) :
    Crossing s P (fun i => Q i \ H) := by
  intro i hi j hj ne
  obtain ⟨x,hx,hx'⟩ := cross i hi j hj ne
  exact ⟨x,hx,mem_sdiff.mpr ⟨hx',fun h => disjoint_left.mp (hd i hi) hx (fixed i hi h)⟩⟩

lemma mass_strip_negative {ι : Type*} {s : Finset ι} {P Q : ι → Finset (ZMod M)}
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ Q i) :
    ∑ i ∈ s, mass (P i).card (Q i).card =
      1 / 2^H.card * ∑ i ∈ s, mass (P i).card ((Q i)\H).card := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simpa only [add_zero, card_sdiff_add_card_eq_card (fixed i hi), mass, zero_add]
    using mass_remove (P i).card ((Q i)\H).card 0 H.card

def strippedPrice (k : ℕ) : ℚ := if k = 1 then 3/8 else 1/4

lemma helper_unmatched [NeZero M] (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    (no : ¬ matched A b a) (hh : (helpers A b a).Nonempty) :
    properMass A b a ≤ 1 / 2^(helpers A b a).card * strippedPrice (helpers A b a).card := by
  let H := helpers A b a
  let s := proper A b a
  have hd : ∀ i ∈ s, Disjoint i.1 i.2 := fun _ h => (mem_proper.mp h).disj
  have fixed : ∀ i ∈ s, H ⊆ i.2 := fun _ h => helper_forced board.valid (mem_proper.mp h)
  rw [properMass, mass_strip_negative (P:=Prod.fst) (Q:=Prod.snd) H fixed]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc := strip_negative hd (proper_cross board.valid b a) H fixed
  refine mass_bound (fun i hi => (hd i hi).mono_right sdiff_subset) hc ?_ ?_
  · unfold strippedPrice
    split_ifs <;> norm_num
  · intro i hi
    have hr := mem_proper.mp hi
    have hl := unmatched_rank board hb ha no hr
    have he := hr.balanced
    have hd' := card_sdiff_add_card_eq_card (fixed i hi)
    have hpos : 0 < H.card := card_pos.mpr hh
    change ratio i.1.card (i.2\H).card ≤ strippedPrice H.card
    unfold strippedPrice
    split_ifs with h
    · exact ratio_three (by omega)
    · exact ratio_imbalance (by omega)

end
#print axioms helper_unmatched
end FormalCuts
