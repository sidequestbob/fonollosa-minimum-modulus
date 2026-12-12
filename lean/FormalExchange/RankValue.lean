import FormalExchange.Totals

/-! The pair classes recover the global rank totals, including the boundary r = 1. -/
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M] {m j : ℤ}

omit [NeZero M] in
lemma singleton_count (board : Board A) (hb : b ∈ A) (ha : a ∈ A) (t : ℕ) :
    (fullAt A b a t 1).card = if matchType A b a = (t:ℤ) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i,hi⟩ := full_if_matchType board.valid hb ha h
    apply card_eq_one.mpr
    refine ⟨i,Subset.antisymm ?_ (singleton_subset_iff.mpr hi)⟩
    intro k hk
    obtain ⟨g,_,hg⟩ := mem_fullAt.mp hi
    obtain ⟨f,_,hf⟩ := mem_fullAt.mp hk
    exact mem_singleton.mpr (full_unique board (i:=k) (j:=i)
      (mem_full.mpr f) (mem_full.mpr g) hf hg)
  · exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun i hi =>
      h (matchType_full board hb ha ⟨i,hi⟩))

omit [NeZero M] in
lemma exchange_classes (board : Board A) (six : SixBound A) (t r : ℕ) :
    exchangeMass A t r =
      ∑ z ∈ classes.toFinset, (∑ p ∈ classPairs A z.1 z.2, ((fullAt A p.1 p.2 t r).card : ℝ)) /
        (2 * (pairs A.card : ℝ) * 4^r) := by
  rw [← sum_div, sum_by_class board six (fun b a => ((fullAt A b a t r).card:ℝ))]
  unfold exchangeMass fullCount overPairs
  push_cast
  rfl

lemma rank_one (board : Board A) (six : SixBound A) (t : ℕ) :
    exchangeMass A t 1 = rankValue A.card (profile A) t 1 := by
  rw [exchange_classes board six,rankValue,if_pos rfl]
  refine sum_congr rfl fun z _ => ?_
  have h : ∀ p ∈ classPairs A z.1 z.2,
      ((fullAt A p.1 p.2 t 1).card:ℝ) = if z.1 = (t:ℤ) then 1 else 0 := by
    intro p hp
    obtain ⟨hb,ha,_⟩ := mem_classPairs.mp hp
    rw [singleton_count board hb (mem_erase.mp ha).2, (class_tag_eq hp).1]
    split_ifs <;> norm_num
  rw [sum_congr rfl h, sum_const,nsmul_eq_mul]
  change _ = if z.1 = (t:ℤ) then classP A z.1 z.2 / 4 else 0
  unfold classP
  split_ifs <;> ring

omit [NeZero M] in
lemma mass_off (board : Board A) (six : SixBound A) {t r : ℕ}
    (h : ¬ ((m,j) ∈ higherClasses ∧ (t,r) ∈ higherRanks A.card m j)) :
    classMass A m j t r = 0 := by
  unfold classMass
  split_ifs with hr
  · have zero (p : ZMod M × ZMod M) (hp : p ∈ classPairs A m j) :
        ((fullAt A p.1 p.2 t r).card : ℝ) = 0 := by
      have empty : fullAt A p.1 p.2 t r = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨g,f,k⟩ := mem_fullAt.mp hi
        have high : i ∈ higher A p.1 p.2 := mem_higher.mpr ⟨g,by omega⟩
        have m' := class_higher board six hp ⟨i,high⟩
        have a := class_rank board hp high
        rw [f,k] at a
        exact h ⟨m',a⟩
      simp [empty]
    rw [sum_eq_zero zero,zero_div]
  · rfl

theorem rank_identity (board : Board A) (six : SixBound A) (t r : ℕ)
    (rank : (t,r) ∈ ranks A.card) :
    exchangeMass A t r = rankValue A.card (profile A) t r := by
  by_cases rt : r = 1
  · exact rt.symm ▸ rank_one board six t
  have hr : 2 ≤ r := by have := (rank_membership.mp rank).2.1; omega
  rw [exchange_classes board six,rankValue,if_neg rt]
  calc
    _ = ∑ z ∈ classes.toFinset, classMass A z.1 z.2 t r := by simp only [classMass,if_pos hr]
    _ = ∑ z ∈ higherClasses.toFinset, classMass A z.1 z.2 t r := by
      symm
      refine sum_subset ?_ ?_
      · intro z hz
        exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
      · intro z _ h
        exact mass_off board six fun k => h (List.mem_toFinset.mpr k.1)
    _ = _ := by
      refine sum_congr rfl fun z _ => ?_
      split_ifs with e
      · rfl
      · exact mass_off board six fun k => e k.2

end
#print axioms rank_identity
end FormalExchange
