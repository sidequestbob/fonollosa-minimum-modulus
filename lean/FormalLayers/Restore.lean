import FormalLayers.Pivots
import FormalLayers.Layers

/-! Counting common parts of two pivots. A restored mask pair has one common
set C, split into the two distinguished labels and the remaining labels. -/
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A B C P Q U V : Finset G} {a b : G} {s i r t : ℕ}

lemma split_partition (hu : U ⊆ A ∩ B) (hv : V ⊆ A\B) :
    U ∪ V ⊆ A ∧ (U ∪ V) ∩ B = U ∧ (U ∪ V)\B = V := by
  refine ⟨union_subset (hu.trans inter_subset_left) (hv.trans sdiff_subset), ?_, ?_⟩
  · ext x
    rw [mem_inter,mem_union]
    have h₁ : x ∈ U → x ∈ B := fun h => (mem_inter.mp (hu h)).2
    have h₂ : x ∈ V → x ∉ B := fun h => (mem_sdiff.mp (hv h)).2
    tauto
  · ext x
    rw [mem_sdiff,mem_union]
    have h₁ : x ∈ U → x ∈ B := fun h => (mem_inter.mp (hu h)).2
    have h₂ : x ∈ V → x ∉ B := fun h => (mem_sdiff.mp (hv h)).2
    tauto

lemma restore_partition (A B : Finset G) (s i r t : ℕ) :
    (A.powerset.filter fun C => r+C.card+2 = s ∧ t+(C ∩ B).card = i).card =
      if t ≤ i ∧ r+i+2 ≤ s+t then
        (A∩B).card.choose (i-t) * (A\B).card.choose (s+t-r-i-2)
      else 0 := by
  split
  · rename_i h
    rw [← card_powersetCard,← card_powersetCard,← card_product]
    refine card_bij' (fun C _ => (C∩B,C\B)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro C hC
      obtain ⟨hc,he,hf⟩ := mem_filter.mp hC
      have hh := card_sdiff_add_card_inter C B
      have hc' := mem_powerset.mp hc
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_inter hc' Subset.rfl,
        by dsimp only; omega⟩,
        mem_powersetCard.mpr ⟨sdiff_subset_sdiff hc' Subset.rfl,by dsimp only; omega⟩⟩
    · rintro ⟨U,V⟩ hp
      obtain ⟨⟨hu,heu⟩,⟨hv,hev⟩⟩ := (mem_product.trans (and_congr mem_powersetCard
        mem_powersetCard)).mp hp
      obtain ⟨hs,h₁,h₂⟩ := split_partition hu hv
      have hh := card_sdiff_add_card_inter (U∪V) B
      rw [h₁,h₂] at hh
      refine mem_filter.mpr ⟨mem_powerset.mpr hs,by dsimp only at *; omega,?_⟩
      change t + ((U ∪ V) ∩ B).card = i
      rw [h₁]
      omega
    · intro C _
      exact (union_comm _ _).trans (sdiff_union_inter ..)
    · rintro ⟨U,V⟩ hp
      obtain ⟨hu,hv⟩ := mem_product.mp hp
      obtain ⟨_,h₁,h₂⟩ := split_partition (mem_powersetCard.mp hu).1 (mem_powersetCard.mp hv).1
      exact Prod.ext h₁ h₂
  · rename_i h
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem fun C hC => ?_
    obtain ⟨_,he,hf⟩ := mem_filter.mp hC
    have hh := card_sdiff_add_card_inter C B
    omega

lemma pair_inter_card (hne : a ≠ b) (C : Finset G) :
    (C ∩ {b,a}).card = (if b ∈ C then 1 else 0) + (if a ∈ C then 1 else 0) := by
  by_cases h : b ∈ C
  · rw [inter_insert_of_mem h,card_insert_of_notMem (by simp [hne.symm])]
    by_cases k : a ∈ C <;> simp [h,k]
  · rw [inter_insert_of_notMem h]
    by_cases k : a ∈ C <;> simp [h,k]

def restored (A : Finset G) (b a : G) (P Q : Finset G) (s i : ℕ) : Finset (Finset G) :=
  (A\(P∪Q)).powerset.filter fun C =>
    P.card + C.card + 2 = s ∧ rowType b a P Q + (C ∩ {b,a}).card = i

lemma mem_restored :
    C ∈ restored A b a P Q s i ↔ C ⊆ A ∧ Disjoint P C ∧ Disjoint Q C ∧
      P.card+C.card+2 = s ∧ rowType b a P Q + (C ∩ {b,a}).card = i := by
  rw [restored,mem_filter,mem_powerset]
  have hh : C ⊆ A\(P∪Q) ↔ C ⊆ A ∧ Disjoint P C ∧ Disjoint Q C := by
    constructor
    · intro h
      exact ⟨h.trans sdiff_subset, disjoint_left.mpr fun _ hp hc =>
        (mem_sdiff.mp (h hc)).2 (mem_union.mpr (.inl hp)), disjoint_left.mpr fun _ hq hc =>
        (mem_sdiff.mp (h hc)).2 (mem_union.mpr (.inr hq))⟩
    · rintro ⟨h,hp,hq⟩ x hx
      exact mem_sdiff.mpr ⟨h hx,fun hy => (mem_union.mp hy).elim
        (fun k => disjoint_left.mp hp k hx) (fun k => disjoint_left.mp hq k hx)⟩
  rw [hh]
  tauto

lemma rowType_union (b a : G) (hne : a ≠ b) (hp : Disjoint P C) (hq : Disjoint Q C) :
    rowType b a (P ∪ C) (Q ∪ C) = rowType b a P Q + (C ∩ {b,a}).card := by
  rw [pair_inter_card hne]
  have hb' : b ∈ P → b ∉ C := fun h => disjoint_left.mp hp h
  have ha' : a ∈ Q → a ∉ C := fun h => disjoint_left.mp hq h
  simp only [rowType,mem_union]
  split_ifs <;> first | omega | tauto

variable [AddCommGroup G]

lemma FullRow.restore_sizes (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    ((A\(P∪Q)) ∩ {b,a}).card = 2-rowType b a P Q ∧
    ((A\(P∪Q))\{b,a}).card = A.card+rowType b a P Q-2-2*P.card := by
  have e : (A\(P∪Q))\{b,a} = A\(insert b P ∪ insert a Q) := by
    ext x
    simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    tauto
  have hp := card_sdiff_add_card_eq_card
    (union_subset (insert_subset hb h.pos) (insert_subset ha h.neg))
  rw [card_union_of_disjoint (h.pinned hv hb ha hne)] at hp
  have hu := card_sdiff_add_card_eq_card (union_subset h.pos h.neg)
  rw [card_union_of_disjoint h.disj] at hu
  have hh := card_sdiff_add_card_inter (A\(P∪Q)) {b,a}
  rw [e] at hh ⊢
  have h₁ := card_insert_indicator b P
  have h₂ := card_insert_indicator a Q
  have h₃ := h.balanced
  unfold rowType
  omega

theorem restored_card (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) (s i : ℕ) :
    (restored A b a P Q s i).card = restorations A.card s (rowType b a P Q) P.card i := by
  obtain ⟨h₁,h₂⟩ := h.restore_sizes hv hb ha hne
  rw [restored,restore_partition,h₁,h₂,restorations]
  simp only [binom_eq_choose]

end
#print axioms restored_card
end FormalLayers
