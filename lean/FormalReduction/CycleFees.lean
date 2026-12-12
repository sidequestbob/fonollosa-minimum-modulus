import FormalReduction.Returns
import FormalReduction.LocalFees

/-!
A unit transfer for each defined partial translation. Equal-gain
siblings have receipt at most two at each receiver, including
the only delicate case of three siblings.
-/

namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)}
    {b : ZMod N} {S T U R : Cube A}
    {D F : Finset (Cube A)} {f : Cube A → Cube A} {e : ℤ}

def level (f : Cube A → Cube A) (D : Finset (Cube A)) (e : ℤ) :=
  D.filter fun S => gain f S = e

def Linked (f : Cube A → Cube A) (D : Finset (Cube A)) (e : ℤ) (R S : Cube A) : Prop :=
  S ∈ D ∧ gain f S = e ∧ R ∈ receivers f S

theorem sender_linked (h : S ∈ senders f (level f D e) R) : Linked f D e R S := by
  obtain ⟨mem,send⟩ := mem_filter.mp h
  obtain ⟨hs,he⟩ := mem_filter.mp mem
  exact ⟨hs,he,send⟩

theorem Returns.sender_count (t : Returns A C b D f)
    (group : ∀ S ∈ F, Linked f D e R S) (hs : S ∈ F) : F.card ≤ p f S + 2 := by
  obtain ⟨index,h,inj⟩ := sibling_indices (fun _ hx => (group _ hx).2.2)
  have bound := sibling_bound index h inj hs (Subset.refl _) (by
    intro T ht ne
    exact t.sibling (group S hs).1 (group T ht).1 (h S hs) (h T ht) ne
      ((group S hs).2.1.trans (group T ht).2.1.symm))
  have := t.gain_le (group S hs).1
  omega

/-- Two of three siblings cannot both delete only their own
index. Their two forced additions would give a common swap. -/
theorem Returns.three_count (t : Returns A C b D f) (inj : DoubleInj A)
    (hs : Linked f D e R S) (ht : Linked f D e R T) (hu : Linked f D e R U)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (small : p f S ≤ p f T) : 2 ≤ p f T := by
  by_contra! h
  obtain ⟨i,hi⟩ := sends_iff.mp hs.2.2
  obtain ⟨j,hj⟩ := sends_iff.mp ht.2.2
  obtain ⟨k,hk⟩ := sends_iff.mp hu.2.2
  have si := t.sibling hs.1 ht.1 hi hj st (hs.2.1.trans ht.2.1.symm)
  have tj := t.sibling ht.1 hs.1 hj hi st.symm (ht.2.1.trans hs.2.1.symm)
  have sk := t.sibling hs.1 hu.1 hi hk su (hs.2.1.trans hu.2.1.symm)
  have tk := t.sibling ht.1 hu.1 hj hk tu (ht.2.1.trans hu.2.1.symm)
  have ps := added_card f S
  have pt := added_card f T
  have gs := t.gain_le hs.1
  have gt := t.gain_le ht.1
  exact no_common_third inj (Subset.refl _) hi hj hk st su tu
    ((t.delta hs.1).trans (t.delta ht.1).symm) si tj sk tk
    (by omega) (by omega) (by omega) (by omega)

theorem Returns.group_fee (t : Returns A C b D f) (inj : DoubleInj A)
    (group : ∀ S ∈ F, Linked f D e R S) :
    (∑ S ∈ F, (1 : ℚ) / p f S) ≤ 2 := by
  by_cases three : F.card = 3
  · obtain ⟨S,hs,small⟩ := exists_min_image F (p f) (card_pos.mp (by omega))
    have rest := card_erase_add_one hs
    obtain ⟨T,U,tu,eq⟩ := card_eq_two.mp (show (F.erase S).card = 2 by omega)
    have mt : T ∈ F.erase S := by rw [eq]; simp
    have mu : U ∈ F.erase S := by rw [eq]; simp
    obtain ⟨ts,ht⟩ := mem_erase.mp mt
    obtain ⟨us,hu⟩ := mem_erase.mp mu
    have ps : 1 ≤ p f S := t.pos (group _ hs).1
    have pt := t.three_count inj (group _ hs) (group _ ht) (group _ hu)
      ts.symm us.symm tu (small _ ht)
    have pu := t.three_count inj (group _ hs) (group _ hu) (group _ ht)
      us.symm ts.symm tu.symm (small _ hu)
    have first : (1 : ℚ) / p f S ≤ 1 :=
      div_le_self (by norm_num) (by exact_mod_cast ps)
    have second : (1 : ℚ) / p f T ≤ 1/2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast pt)
    have third : (1 : ℚ) / p f U ≤ 1/2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast pu)
    rw [← sum_erase_add _ _ hs,eq,sum_pair tu]
    linarith
  have bound (S) (hs : S ∈ F) : F.card * 1 ≤ 2 * p f S := by
    have := t.sender_count group hs
    have := t.pos (group _ hs).1
    omega
  simpa using reciprocal_cap F (fun _ => 1) (p f) le_rfl
    (fun _ hs => t.pos (group _ hs).1) bound

theorem Returns.level_bound (t : Returns A C b D f) (inj : DoubleInj A)
    (e : ℤ) (B : Finset (Cube A))
    (cover : ∀ R S, Linked f D e R S → R ∈ B) :
    (level f D e).card ≤ 2 * B.card := by
  have le : (∑ R, ∑ S ∈ senders f (level f D e) R, (1 : ℚ) / p f S) ≤
      ∑ R, if R ∈ B then (2 : ℚ) else 0 := by
    apply sum_le_sum
    intro R _
    split
    · exact t.group_fee inj (fun _ hs => sender_linked hs)
    · rename_i h
      have empty : senders f (level f D e) R = ∅ := by
        exact eq_empty_of_forall_notMem (fun S hs => h (cover R S (sender_linked hs)))
      rw [empty,sum_empty]
  rw [transfer f (level f D e) (fun _ => (1 : ℚ)) (fun _ hs => t.pos (mem_filter.mp hs).1),
    sum_ite_mem,univ_inter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm] at le
  exact_mod_cast le

theorem Returns.level_one (t : Returns A C b D f) (inj : DoubleInj A) :
    (level f D 1).card ≤ 2 * (kept A C \ D).card := by
  apply t.level_bound inj
  intro R S h
  obtain ⟨i,send⟩ := sends_iff.mp h.2.2
  refine mem_sdiff.mpr ⟨t.receiver_kept h.1 send,fun hr => ?_⟩
  have higher := t.receiver_higher h.1 hr send
  have := t.gain_le hr
  rw [h.2.1] at higher
  omega

theorem Returns.level_zero (t : Returns A C b D f) (inj : DoubleInj A) :
    (level f D 0).card ≤ 6 * (kept A C \ D).card := by
  let B := (kept A C \ D) ∪ level f D 1
  have le : (level f D 0).card ≤ 2 * B.card := by
    apply t.level_bound inj
    intro R S h
    obtain ⟨i,send⟩ := sends_iff.mp h.2.2
    by_cases hr : R ∈ D
    · have higher := t.receiver_higher h.1 hr send
      have := t.gain_le hr
      rw [h.2.1] at higher
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hr,by omega⟩))
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨t.receiver_kept h.1 send,hr⟩))
  have count : B.card ≤ (kept A C \ D).card + (level f D 1).card := card_union_le _ _
  have := t.level_one inj
  omega

end Research.Modulus.Orbit
