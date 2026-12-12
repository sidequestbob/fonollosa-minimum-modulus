import FormalExchange.Limits

/-! The balanced-row hypotheses and the two counts after reversing a singleton. -/
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

abbrev Side (M : ℕ) := Inventory M → Finset (ZMod M)

def atRank (s : Finset (Inventory M)) (P : Side M) (k : ℕ) :=
  s.filter (fun i => (P i).card = k)

/-- The only two inputs from the sharp balanced row estimates. -/
structure Sharp (A : Finset (ZMod M)) : Prop where
  twos : ∀ {s : Finset (Inventory M)} {P Q : Side M} {z : ZMod M},
    Fixed A s P Q z → (∀ i ∈ s, (P i).card = (Q i).card) → (atRank s P 2).card ≤ 3
  bound : ∀ {s : Finset (Inventory M)} {P Q : Side M} {z : ZMod M},
    Fixed A s P Q z → (∀ i ∈ s, (P i).card = (Q i).card) →
    (∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3/512 →
    (∑ i ∈ s, mass (P i).card (Q i).card) ≤
      67/256 + e - e * (atRank s P 2).card

lemma unassisted (board : Board A) (sharp : Sharp A) : UnassistedBound A := by
  intro b hb a ha no _
  have g := sharp.bound (proper_fixed A b a) (fun _ hi => (mem_proper.mp hi).balanced)
    (fun _ hi => unmatched_rank board hb ha no (mem_proper.mp hi)) 0 (.inl rfl)
  simpa [properMass,rowBound] using g

variable {s : Finset (Inventory M)} {U V : Side M} {z : ZMod M}

lemma atRank_mono (s : Finset (Inventory M)) (U : Side M) (k : ℕ) : atRank s U k ⊆ s :=
  filter_subset ..

lemma atRank_one (board : Board A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card) : (atRank s U 1).card ≤ 1 := by
  refine (h.mono (atRank_mono s U 1)).singleton_bound board (fun _ hi => (mem_filter.mp hi).2) ?_
  intro i hi
  obtain ⟨hi,k⟩ := mem_filter.mp hi
  exact (bal i hi).symm.trans k

lemma atRank_next (board : Board A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card) (one : (atRank s U 1).Nonempty) :
    (atRank s U 2).card ≤ 1 := by
  obtain ⟨i,hi⟩ := one
  obtain ⟨hi,rank⟩ := mem_filter.mp hi
  obtain ⟨x,hx⟩ := card_eq_one.mp rank
  obtain ⟨y,hy⟩ := card_eq_one.mp ((bal i hi).symm.trans rank)
  have hc := h.crossing_of_balanced board.valid bal
  have neq (j : Inventory M) (hj : j ∈ atRank s U 2) : j ≠ i := by
    intro e
    have := (mem_filter.mp hj).2
    subst j; omega
  have hp (j : Inventory M) (hj : j ∈ atRank s U 2) : ({y} : Finset _) ⊆ U j := by
    obtain ⟨u,hu,hu'⟩ := hc j (mem_filter.mp hj).1 i hi (neq j hj)
    rw [hy] at hu'
    exact singleton_subset_iff.mpr (mem_singleton.mp hu' ▸ hu)
  have hq (j : Inventory M) (hj : j ∈ atRank s U 2) : ({x} : Finset _) ⊆ V j := by
    obtain ⟨u,hu,hu'⟩ := hc i hi j (mem_filter.mp hj).1 (neq j hj).symm
    rw [hx] at hu
    exact singleton_subset_iff.mpr (mem_singleton.mp hu ▸ hu')
  apply ((h.mono (atRank_mono s U 2)).strip hp hq).singleton_bound board
  · intro j hj
    rw [card_sdiff_of_subset (hp j hj),(mem_filter.mp hj).2,card_singleton]
  · intro j hj
    rw [card_sdiff_of_subset (hq j hj),← bal j (mem_filter.mp hj).1,(mem_filter.mp hj).2,
      card_singleton]

lemma atRank_pinned [NeZero M] (board : Board A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card) (pin : ∀ i ∈ s, a ∈ V i) :
    (atRank s U 2).card + 2*(atRank s U 1).card ≤ 2 := by
  have one := atRank_one board h bal
  by_cases some : (atRank s U 1).Nonempty
  · have empty : atRank s U 2 = ∅ := by
      obtain ⟨i,hi⟩ := some
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      have vi : V i = {a} := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (pin i hi))
        (by rw [card_singleton,← bal i hi,e]) |>.symm
      refine eq_empty_of_forall_notMem fun j hj => ?_
      obtain ⟨hj,k⟩ := mem_filter.mp hj
      have ne : j ≠ i := by rintro rfl; omega
      obtain ⟨x,hx,hx'⟩ := h.crossing_of_balanced board.valid bal j hj i hi ne
      rw [vi] at hx'
      exact disjoint_left.mp (h.disj j hj) (mem_singleton.mp hx' ▸ hx) (pin j hj)
    rw [empty,card_empty]
    omega
  · rw [not_nonempty_iff_eq_empty.mp some,card_empty,mul_zero,add_zero]
    have strip : ∀ i ∈ s, ({a} : Finset _) ⊆ V i := fun i hi => singleton_subset_iff.mpr (pin i hi)
    have g := h.strip (X:=∅) (fun _ _ => empty_subset _) strip
    have gain : ∀ i ∈ s, (U i \ ∅).card = (V i \ {a}).card + 1 := by
      intro i hi
      rw [sdiff_empty,bal i hi]
      simpa using (card_sdiff_add_card_eq_card (strip i hi)).symm
    apply (card_le_card _).trans (g.gain_one_count board gain)
    intro i hi
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by simp [card_sdiff_of_subset (strip i hi),← bal i hi,e]⟩

lemma atRank_swap (bal : ∀ i ∈ s, (U i).card = (V i).card) (k : ℕ) :
    atRank s U k = atRank s V k :=
  filter_congr fun i hi => by rw [bal i hi]

lemma count_pair_bound (board : Board A) (sharp : Sharp A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card) :
    (atRank s U 2).card + 2*(atRank s U 1).card ≤ 3 := by
  have one := atRank_one board h bal
  by_cases some : (atRank s U 1).Nonempty
  · have := atRank_next board h bal some
    omega
  · rw [not_nonempty_iff_eq_empty.mp some,card_empty,mul_zero,add_zero]
    exact sharp.twos h bal

lemma shifted_mass_bound [NeZero M] (board : Board A) (sharp : Sharp A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card)
    (nonzero : z ≠ 0) (pos : ∀ i ∈ s, 1 ≤ (U i).card) (e : ℚ) (he : e = 0 ∨ e = 3/512) :
    (∑ i ∈ s, mass (U i).card (V i).card) ≤
      67/256 + e - e*(atRank s U 2).card + (1/3-67/256)*(atRank s U 1).card := by
  by_cases some : (atRank s U 1).Nonempty
  · have one : (atRank s U 1).card = 1 :=
      Nat.le_antisymm (atRank_one board h bal) (card_pos.mpr some)
    have two : ((atRank s U 2).card:ℚ) ≤ 1 := by exact_mod_cast atRank_next board h bal some
    have third := h.balanced_strict board bal nonzero
    rw [one,Nat.cast_one]
    rcases he with rfl|rfl <;> linarith
  · have big (i : Inventory M) (hi : i ∈ s) : 2 ≤ (U i).card := by
      have h := pos i hi
      by_contra! h'
      exact some ⟨i,mem_filter.mpr ⟨hi,by omega⟩⟩
    rw [not_nonempty_iff_eq_empty.mp some,card_empty,Nat.cast_zero,mul_zero,add_zero]
    exact sharp.bound h bal big e he

end
end FormalExchange
