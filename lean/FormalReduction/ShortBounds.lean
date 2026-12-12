import FormalReduction.Swaps
import FormalReduction.Pricing

/-!
Derivation of the local denominator bounds used in the arithmetic
check. The distinguished first sender has a deletion count no
smaller than the second. The other senders need no ordering.
-/

namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g i j k : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S T U : Cube E}

theorem Moves.delta_eq (m : Moves A E g f r) (same : r S = r T) :
    (f S).val.val.sum - S.val.val.sum = (f T).val.val.sum - T.val.val.sum := by
  rw [m.step,m.step,same]

theorem Moves.pair_cost (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (ne : S ≠ T) :
    hit (r S) (r T) ≤ (p f S : ℤ) + (r S).2 := by
  rw [← m.change,← added_card]
  unfold hit
  split
  · have := card_pos.mpr ⟨j,h.added_other h' ne (m.sibling h h' ne (by assumption))⟩
    omega
  · omega

theorem Moves.triple_cost (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U) :
    hit (r S) (r T) + hit (r S) (r U) ≤ (p f S : ℤ) + (r S).2 := by
  by_cases a : Test (r S) (r T)
  · by_cases b : Test (r S) (r U)
    · have sub : ({j,k} : Finset (ZMod N)) ⊆ added f S :=
        insert_subset (h.added_other h' st (m.sibling h h' st a))
          (singleton_subset_iff.mpr (h.added_other h'' su (m.sibling h h'' su b)))
      have le := card_le_card sub
      rw [card_pair (h'.ne h'' tu)] at le
      rw [← m.change,← added_card]
      simp only [hit,if_pos a,if_pos b]
      omega
    · simpa only [hit,if_neg b,add_zero] using m.pair_cost h h' st
  · simpa only [hit,if_neg a,zero_add] using m.pair_cost h h'' su

theorem Moves.joint_cost (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (ne : S ≠ T) (joint : Joint (r S) (r T) (r R)) :
    2 ≤ p f S := by
  obtain ⟨z,hz,_,no,_⟩ := m.joint h h' ne joint
  have iz : i ≠ z := fun e => h.outside (e.symm ▸ hz)
  have old : z ∈ S.val := h.source.symm ▸ mem_insert_of_mem hz
  have sub : ({i,z} : Finset (ZMod N)) ⊆ removed f S :=
    insert_subset h.deleted (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨old,no⟩))
  exact (card_pair iz).symm.le.trans (card_le_card sub)

/-- Two unit deletions would swap the two indices, contradicting
injectivity of doubling directly. -/
theorem Moves.red_pair (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (hs : r S = red) (ht : r T = red) (larger : p f T ≤ p f S) : 2 ≤ p f S := by
  by_contra! small
  have eq := hs.trans ht.symm
  have qs := added_card f S
  have qt := added_card f T
  rw [m.change,hs,show red.2 = 0 from rfl] at qs
  rw [m.change,ht,show red.2 = 0 from rfl] at qt
  have si := m.sibling h h' ne (by rw [eq]; exact test_self _)
  have tj := m.sibling h' h ne.symm (by rw [eq]; exact test_self _)
  exact no_common_swap inj m.exterior h h' ne (m.delta_eq eq) si tj ∅ ∅
    (by simp) (by simp) (by simp) (by simp) (empty_subset _) (empty_subset _)
    (empty_subset _) (empty_subset _) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega)

/-- For homogeneous red triples the common deletion supplied by
the joint test makes all residual parts identical in a putative
pair of two-deletion moves. -/
theorem Moves.red_triple (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (hs : r S = red) (ht : r T = red) (hu : r U = red)
    (joint : Joint (r S) (r T) (r R)) (larger : p f T ≤ p f S) : 3 ≤ p f S := by
  by_contra! small
  have qs := added_card f S
  have qt := added_card f T
  rw [m.change,hs,show red.2 = 0 from rfl] at qs
  rw [m.change,ht,show red.2 = 0 from rfl] at qt
  have si := m.sibling h h' st joint.1
  have tj := m.sibling h' h st.symm joint.2.1
  have sk := m.sibling h h'' su (by rw [hs,hu]; exact test_self _)
  have tk := m.sibling h' h'' tu (by rw [ht,hu]; exact test_self _)
  obtain ⟨z,hz,_,zs,zt⟩ := m.joint h h' st joint
  have iz : i ≠ z := fun e => h.outside (e.symm ▸ hz)
  have jz : j ≠ z := fun e => h'.outside (e.symm ▸ hz)
  have delS : z ∈ removed f S := mem_sdiff.mpr ⟨h.source.symm ▸ mem_insert_of_mem hz,zs⟩
  have delT : z ∈ removed f T := mem_sdiff.mpr ⟨h'.source.symm ▸ mem_insert_of_mem hz,zt⟩
  exact no_common_swap inj m.exterior h h' st (m.delta_eq (hs.trans ht.symm)) si tj {z} {k}
    (by simp [iz]) (by simp [jz]) (by simp [h.ne h'' su]) (by simp [h'.ne h'' tu])
    (singleton_subset_iff.mpr delS) (singleton_subset_iff.mpr delT)
    (singleton_subset_iff.mpr (h.added_other h'' su sk))
    (singleton_subset_iff.mpr (h'.added_other h'' tu tk))
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)

theorem Moves.high_triple (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (hs : r S = high) (ht : r T = high) (hu : r U = high)
    (larger : p f T ≤ p f S) : 2 ≤ p f S := by
  by_contra! small
  have qs := added_card f S
  have qt := added_card f T
  rw [m.change,hs,show high.2 = 1 from rfl] at qs
  rw [m.change,ht,show high.2 = 1 from rfl] at qt
  have si := m.sibling h h' st (by rw [hs,ht]; exact test_self _)
  have tj := m.sibling h' h st.symm (by rw [ht,hs]; exact test_self _)
  have sk := m.sibling h h'' su (by rw [hs,hu]; exact test_self _)
  have tk := m.sibling h' h'' tu (by rw [ht,hu]; exact test_self _)
  exact no_common_third inj m.exterior h h' h'' st su tu (m.delta_eq (hs.trans ht.symm))
    si tj sk tk (by omega) (by omega) (by omega) (by omega)

theorem Moves.denTwo_bound (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (first : Bool) (larger : first = true → p f T ≤ p f S) :
    denTwo first (r R) (r S) (r T) ≤ p f S := by
  apply max_le
  · split
    · rename_i e
      rcases e with joint | ⟨hf,hs,ht⟩
      · exact m.joint_cost h h' ne joint
      · exact m.red_pair inj h h' ne hs ht (larger hf)
    · exact h.pos
  · have := m.pair_cost h h' ne
    omega

theorem Moves.denThree_bound (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (first : Bool) (larger : first = true → p f T ≤ p f S) :
    denThree first (r R) (r S) (r T) (r U) ≤ p f S := by
  apply max_le
  · unfold special
    split
    · rename_i e
      obtain ⟨hf,hs,ht,hu,joint⟩ := e
      exact m.red_triple inj h h' h'' st su tu hs ht hu joint (larger hf)
    split
    · rename_i e
      obtain ⟨hf,hs,ht,hu⟩ := e
      exact m.high_triple inj h h' h'' st su tu hs ht hu (larger hf)
    · exact h.pos
  · apply max_le
    · split
      · rename_i e
        rcases e with e | e
        · exact m.joint_cost h h' st e
        · exact m.joint_cost h h'' su e
      · exact h.pos
    · have := m.triple_cost h h' h'' st su tu
      omega

theorem fee_anti {a : Step} {p q : ℕ} (h : 0 < p) (e : p ≤ q) :
    fee a q ≤ fee a p := by
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h) (by exact_mod_cast e)

end Research.Modulus.Path
