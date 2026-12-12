import FormalCenters.Cycles
import FormalExchange.Siblings

/-! Exact local tests for the match and its type when at least two helpers act. -/
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable {m : ℤ} {j : ℕ}

abbrev degree (A : Finset (ZMod M)) (c b : ZMod M) :=
  (helpers A b (step c b)).card

lemma degree_bound (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b) :
    degree A c b + 1 ≤ (domain A c).card := by
  obtain ⟨hb,ha⟩ := mem_domain.mp hb
  simpa only [degree,center_step] using helper_size board hb (mem_erase.mpr ⟨ab,ha⟩)

lemma degree_followed (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (ha : step c b ∈ domain A c) :
    degree A c b + 2 ≤ (domain A c).card := by
  obtain ⟨hb,ha'⟩ := mem_domain.mp hb
  simpa only [degree,center_step] using
    helper_followed board hb (mem_erase.mpr ⟨ab,ha'⟩) (by rwa [center_step])

lemma degree_not_two (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (big : 2 ≤ degree A c b) : step c (step c b) ≠ b := by
  intro e
  have ha := mem_domain.mpr ⟨(mem_domain.mp hb).2,by rw [e]; exact (mem_domain.mp hb).1⟩
  have t := degree_followed board hb ab ha
  exact no_two board (by omega) hb e

lemma high_tag (board : Board A) (high : 2 ≤ (helpers A b a).card) :
    helpTag A b a = ((helpers A b a).card : ℤ) := by
  have no : helpers A a b = ∅ := by
    by_contra e
    have := (both_helpers board.valid
      (card_pos.mp (by omega : 0 < (helpers A b a).card))
      (nonempty_iff_ne_empty.mpr e)).1
    omega
  simp [helpTag,helpCount,no]

lemma many_active {p : Pair M} (h : p ∈ classPairs A m j) (pos : 1 ≤ j)
    (act : active A p) : (helpers A p.1 p.2).card = j := by
  rcases tag_positive (class_tag_eq h).2 (by omega) with ⟨u,_⟩ | ⟨_,u⟩
  · simpa using u
  · exact (act.ne_empty u).elim

lemma following_match (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (big : 2 ≤ degree A c b) (ha : step c b ∈ domain A c) :
    matchType A b (step c b) = 1 := by
  have out := center_outside board (show 2 ≤ (domain A c).card by
    have := degree_bound board hb ab; omega)
  have no := degree_not_two board hb ab big
  obtain ⟨hbA,haA⟩ := mem_domain.mp hb
  have h : FullRow A b (step c b) {step c (step c b)} {step c b} := by
    refine ⟨singleton_subset_iff.mpr (mem_domain.mp ha).2,singleton_subset_iff.mpr haA,
      by simp [step_ne out haA],dblStamp_iff.mpr ⟨by simp,?_⟩⟩
    simp [step]
    abel
  rw [single_type_match board hbA haA h (card_singleton _)]
  simp [rowType,Ne.symm no]

lemma has_following (board : Board A) (hb : b ∈ domain A c)
    (big : 2 ≤ degree A c b) (exists_match : matchType A b (step c b) ≠ -1) :
    step c b ∈ domain A c := by
  obtain ⟨hb,ha⟩ := mem_domain.mp hb
  have hm : ∃ t : ℕ, matchType A b (step c b) = t := by
    rcases match_cases A b (step c b) with h | h | h | h
    · exact (exists_match h).elim
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨t,mt⟩ := hm
  obtain ⟨⟨P,Q⟩,hp⟩ := full_if_matchType board.valid hb ha mt
  obtain ⟨h,_,r⟩ := mem_fullAt.mp hp
  change FullRow A b (step c b) P Q at h
  have one : P.card = 1 := r
  have one' := h.balanced.symm.trans one
  have qa : step c b ∈ Q := by
    by_contra e
    have bound := card_le_card (full_forces board.valid h e)
    unfold degree at big
    omega
  obtain ⟨x,rfl⟩ := card_eq_one.mp one
  obtain ⟨a,rfl⟩ := card_eq_one.mp one'
  obtain rfl := mem_singleton.mp qa
  have u := type_one_follow h
  rw [center_step] at u
  exact mem_domain.mpr ⟨ha, u.symm ▸ h.pos (mem_singleton_self x)⟩

lemma type_by_start (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (big : 2 ≤ degree A c b) :
    matchType A b (step c b) = if b ∈ starts A c then 1 else -1 := by
  split_ifs with h
  · exact following_match board hb ab big (mem_starts.mp h).2
  · exact Classical.byContradiction fun e => h (mem_starts.mpr ⟨hb,has_following board hb big e⟩)

lemma endpoint_of_end (board : Board A) (ne : step c b ≠ b)
    (h : b ∈ ends A c) (row : FullRow A b (step c b) P Q) : step c b ∈ Q := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  obtain ⟨hz,hb⟩ := mem_starts.mp hz
  obtain ⟨bA,aA⟩ := mem_domain.mp hb
  have bq := row.out_b (unique_of_valid board.valid) bA aA
  by_contra e
  refine impossible_twice board.valid (mem_domain.mp hz).1
    (((Supported.of_sub row.neg).cons bA).cons aA) ?_ (Supported.of_sub row.pos) ?_ ?_
  · simp [Multiset.nodup_cons,ne,e,bq,Q.nodup]
  · simp only [Multiset.card_cons, ← Finset.card_def,row.balanced]
  · have eq := row.eq
    rw [Multiset.sum_cons,Multiset.sum_cons]
    unfold step at *
    linear_combination -eq

lemma no_proper_end (board : Board A) (ne : step c b ≠ b)
    (h : b ∈ ends A c) : properHigh A b (step c b) = 0 := by
  apply sum_eq_zero
  intro i hi
  have q := endpoint_of_end board ne h (mem_higher.mp hi).1
  have k : rowType b (step c b) i.1 i.2 ≠ 0 := by
    unfold rowType; rw [if_pos q]; omega
  simp [k]

end
end FormalSteps
