import FormalDomains.CrossBounds

/-! Pair the self and cross rules at v+2z and 3z. We keep v even
when it is negative on a self rule. All rows in the mixed family
then have gain one. -/

namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A B C P Q : Finset (ZMod M)} {v z w : ZMod M}
  {R S : Finset (Rule M)} {r : Rule M}

theorem duplicate_overlap (miss : v ∉ P) (absent : v ∉ Q)
    (dup : ¬ (v ::ₘ (P.val + Q.val)).Nodup) : ∃ x ∈ P, x ∈ Q := by
  apply not_disjoint_iff.mp
  intro disj
  exact dup (Multiset.nodup_cons.mpr
    ⟨fun e => (Multiset.mem_add.mp e).elim miss absent,
      Multiset.nodup_add.mpr ⟨P.nodup,Q.nodup,disjoint_val.mpr disj⟩⟩)

namespace Gain

theorem mono (g : Gain A B R w) (sub : S ⊆ R) : Gain A B S w :=
  ⟨g.toFixed.mono sub,fun _ hr => g.gain _ (sub hr)⟩

theorem combine [NeZero M] (a : Gain A B R v) (b : Gain A C S z) (board : Board A)
    (ma : v ∉ A) (mb : z ∉ A)
    (both : ∀ i ∈ R, ∀ j ∈ S, (∃ x ∈ pos B i, x ∈ neg C j) ∧ (∃ x ∈ pos C j, x ∈ neg B i)) :
    massSum B R + massSum C S ≤ 5/16 := by
  let U := R.disjSum S
  let P := Sum.elim (pos B) (pos C)
  let Q := Sum.elim (neg B) (neg C)
  have f : Crossing U P Q := by
    intro i h₁ j h₂ ne
    rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;>
      rcases mem_disjSum.mp h₂ with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · exact a.cross board i hi j hj (fun e => ne (by rw [e]))
    · exact (both i hi j hj).1
    · exact (both j hj i hi).2
    · exact b.cross board i hi j hj (fun e => ne (by rw [e]))
  have d : ∀ i ∈ U, Disjoint (P i) (Q i) := by
    intro i h₁
    rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · exact a.disj i hi
    · exact b.disj i hi
  have g : Mixed A U P Q v z := by
    refine ⟨⟨?_,?_,d,?_⟩,f,?_,?_⟩
    · intro i h₁
      rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · exact a.pos i hi
      · exact b.pos i hi
    · intro i h₁
      rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · exact a.neg i hi
      · exact b.neg i hi
    · intro i hi j hj e _
      by_contra ne
      obtain ⟨x,p,q⟩ := f i hi j hj ne
      exact disjoint_left.mp (d j hj) (e ▸ p) q
    · intro i h₁
      rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · exact Or.inl ⟨a.gain i hi,a.nonsing ma i hi⟩
      · exact Or.inl ⟨b.gain i hi,b.nonsing mb i hi⟩
    · intro i h₁ _
      rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · exact Or.inl (a.shift i hi)
      · exact Or.inr (b.shift i hi)
  have bound := g.bound board
  rw [total,show U = R.disjSum S from rfl,sum_disjSum] at bound
  exact bound

theorem pinned [NeZero M] (g : Gain A B R w) (board : Board A) (ne : w ≠ v)
    (pin : ∀ r ∈ R, v ∈ pos B r) : massSum B R ≤ 1/6 := by
  have hp : ∀ r ∈ R, ({v} : Finset _) ⊆ pos B r :=
    fun r hr => singleton_subset_iff.mpr (pin r hr)
  have hq : ∀ r ∈ R, (∅ : Finset _) ⊆ neg B r := fun _ _ => empty_subset _
  have f := g.toFixed.strip hp hq
  have bal : ∀ r ∈ R, (pos B r \ {v}).card = (neg B r \ ∅).card := by
    intro i hi
    have cp := card_sdiff_add_card_eq_card (hp i hi)
    rw [card_singleton,g.gain i hi] at cp
    rw [sdiff_empty]
    exact Nat.add_right_cancel cp
  have neq : w - disp {v} ∅ ≠ 0 := by simpa [disp,sub_eq_zero] using ne
  have bound := f.balanced_strict board bal neq
  rw [massSum,total,sum_mass_strip hp hq,card_singleton,card_empty,
    show mass 1 0 = 1/2 by norm_num [mass]]
  linarith

end Gain

namespace Pair

theorem crossed (h : Pair A v z) (next : triple v ∈ A)
    (i) (hi : i ∈ h.crossRows) (j) (hj : j ∈ h.b.selfRows) (no : v ∉ pos {z} j) :
    (∃ x ∈ pos {v,z} i, x ∈ neg {z} j) ∧ (∃ x ∈ pos {z} j, x ∈ neg {v,z} i) := by
  have a := h.cross_gain next
  have b := h.b.self_gain
  have pa := a.pos i hi
  have qa := a.neg i hi
  have pb := b.pos j hj
  have qb := b.neg j hj
  have ga := a.gain i hi
  have gb := b.gain j hj
  have sa := a.shift i hi
  have sb := b.shift j hj
  have zpair : z ∈ ({v,z} : Finset _) := by simp
  have vpair : v ∈ ({v,z} : Finset _) := by simp
  have zs := mem_singleton_self z
  have dup := distinct_repeat h.a.board.valid
    (((Supported.of_sub pa).add (Supported.of_sub qb)).cons h.b.label)
    (((Supported.of_sub pb).add (Supported.of_sub qa)).cons h.a.label)
    (by simp only [Multiset.card_cons,Multiset.card_add,card_val]; omega)
    (by
      simp only [Multiset.sum_cons,Multiset.sum_add]
      unfold disp tail at sa
      unfold disp triple at sb
      linear_combination sa - sb)
    (by
      intro e
      have mem : z ∈ v ::ₘ ((pos {z} j).val + (neg {v,z} i).val) :=
        e ▸ Multiset.mem_cons_self _ _
      have mm := (Multiset.mem_cons.mp mem).resolve_left h.ne.symm
      exact (Multiset.mem_add.mp mm).elim (pos_miss zs j) (neg_miss zpair i))
  exact ⟨duplicate_overlap (pos_miss zpair i) (neg_miss zs j) dup.1,
    duplicate_overlap no (neg_miss vpair i) dup.2⟩

theorem joint_bound [NeZero M] (h : Pair A v z) (next : triple v ∈ A)
    (stop : triple z ∉ A) (miss : tail v z ∉ A) :
    2 * density A (K A v z) + density A (L A z) ≤ 23/96 := by
  let P := fun i : Rule M => v ∈ pos {z} i
  let R := h.b.selfRows.filter P
  let S := h.b.selfRows.filter fun i => ¬P i
  have split : massSum {z} R + massSum {z} S = massSum {z} h.b.selfRows :=
    sum_filter_add_sum_filter_not h.b.selfRows P _
  have ne : triple z ≠ v := fun e => stop (e ▸ h.a.label)
  have left := (h.b.self_gain.mono (show R ⊆ h.b.selfRows from filter_subset ..)).pinned
    h.a.board ne (fun _ hi => (mem_filter.mp hi).2)
  have right := (h.cross_gain next).combine
    (h.b.self_gain.mono (show S ⊆ h.b.selfRows from filter_subset ..)) h.a.board miss stop
    (fun i hi j hj => h.crossed next i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
  linarith [h.cross_count,h.b.self_count]

end Pair
end
end FormalDomains
