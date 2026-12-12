import FormalExchange.RowMass

/-! Bounds after stripping labels present on the same side of all rows in a block. -/
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M] {s : Finset (Inventory M)}
variable {j : ℤ}

lemma common_Q_bound (board : Board A) (sub : s ⊆ higher A b a) (H : Finset (ZMod M))
    (size : H.card = j.toNat) (pos : 1 ≤ j) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    rMass s ≤ helperLimit j := by
  have K := strip_Q_fixed s sub H fixed
  have len := card_Q_strip sub H fixed
  rw [rMass_cast sub, mass_strip_negative (P:=Prod.fst) (Q:=Prod.snd) H fixed,size]
  have zero : (0:ℚ) ≤ 1 / 2^j.toNat := by positivity
  by_cases e : j = 1
  · have gain : ∀ i ∈ s, i.1.card = (i.2\H).card + 1 := fun i hi => by
      rw [len i hi,size,e]; rfl
    have low : ∀ i ∈ s, 1 ≤ (i.2\H).card := by
      intro i hi
      have := gain i hi
      have := (mem_higher.mp (sub hi)).2
      omega
    have h := mul_le_mul_of_nonneg_left (K.gain_one board gain low) zero
    have w := (Rat.cast_le (K:=ℝ)).mpr h
    apply w.trans
    norm_num [helperLimit,e]
  · have g := higher_cross board.valid b a
    have cross := strip_negative (fun _ hi => (mem_higher.mp (sub hi)).1.disj) (g.mono sub) H fixed
    have bound := mass_bound K.disj cross (by norm_num : (0:ℚ) ≤ 1/4) (fun i hi =>
      ratio_imbalance (by have := len i hi; omega))
    have w := (Rat.cast_le (K:=ℝ)).mpr (mul_le_mul_of_nonneg_left bound zero)
    apply w.trans
    rw [helperLimit,if_neg e,pow_add]
    push_cast
    exact le_of_eq (by ring)

lemma common_Q_separation (board : Board A) (sub : s ⊆ higher A b a) (H : Finset (ZMod M))
    (size : H.card = j.toNat) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    (∑ i ∈ s, ((4:ℝ)^i.1.card / (Nat.choose (2*i.1.card-j.toNat) i.1.card : ℝ)) /
      4^i.1.card) ≤ 1 := by
  have K := strip_Q_fixed s sub H fixed
  have cross := strip_negative (fun _ hi => (mem_higher.mp (sub hi)).1.disj)
    ((higher_cross board.valid b a).mono sub) H fixed
  apply le_trans (le_of_eq _) (crossing_cost K.disj cross)
  refine sum_congr rfl fun i hi => ?_
  have h := card_Q_strip sub H fixed i hi
  have e : 2*i.1.card-j.toNat = i.1.card + (i.2\H).card := by omega
  rw [div_right_comm,div_self (by positivity),e]

def endpointRows (A : Finset (ZMod M)) (b a : ZMod M) :=
  (higher A b a).filter (fun i => a ∈ i.2)

def interiorRows (A : Finset (ZMod M)) (b a : ZMod M) :=
  (higher A b a).filter (fun i => a ∉ i.2)

def properRows (A : Finset (ZMod M)) (b a : ZMod M) :=
  (higher A b a).filter (fun i => rowType b a i.1 i.2 = 0)

def shortRows (A : Finset (ZMod M)) (b a : ZMod M) (j : ℤ) :=
  (higher A b a).filter (fun i => rowType b a i.1 i.2 = 2 ∨ i.1.card < j.toNat)

omit [NeZero M] in
lemma interior_helpers (hv : Research.Modulus.Valid A) (b a : ZMod M)
    (i : Inventory M) (hi : i ∈ interiorRows A b a) : helpers A b a ⊆ i.2 :=
  full_forces hv (mem_higher.mp (mem_filter.mp hi).1).1 (mem_filter.mp hi).2

omit [NeZero M] in
lemma proper_interior (A : Finset (ZMod M)) (b a : ZMod M) :
    properRows A b a ⊆ interiorRows A b a := by
  intro i hi
  obtain ⟨hi,t⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,fun k => by simp [rowType,k] at t⟩

omit [NeZero M] in
lemma short_endpoint (hv : Research.Modulus.Valid A) (h : (helpers A b a).card = j.toNat) :
    shortRows A b a j ⊆ endpointRows A b a := by
  intro i hi
  obtain ⟨hi,g⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  by_contra miss
  rcases g with t|k
  · simp [rowType,miss] at t
    split_ifs at t; omega
  · have u := (mem_higher.mp hi).1
    have d := card_le_card (full_forces hv u miss)
    rw [h,← u.balanced] at d
    omega

lemma endpoint_bound (board : Board A) (b a : ZMod M) : rMass (endpointRows A b a) ≤ 9/64 := by
  apply le_trans _ (le_of_eq (show helperLimit 1 = 9/64 by norm_num [helperLimit]))
  exact common_Q_bound board (filter_subset _ (higher A b a)) {a} (card_singleton a) le_rfl
    (fun _ hi => singleton_subset_iff.mpr (mem_filter.mp hi).2)

lemma interior_bound (board : Board A) (h : (helpers A b a).card = j.toNat) (pos : 1 ≤ j) :
    rMass (interiorRows A b a) ≤ helperLimit j :=
  common_Q_bound board (filter_subset ..) (helpers A b a) h pos (interior_helpers board.valid b a)

lemma twos_oriented (board : Board A) (h : (helpers A b a).card = j.toNat) (big : 3 ≤ j) :
    (rankRows A b a 2).card ≤ 2 := by
  have t := rank_two_after_strip board
    (show endpointRows A b a ⊆ higher A b a from filter_subset ..) {a}
    (card_singleton a) (fun _ hi => singleton_subset_iff.mpr (mem_filter.mp hi).2)
  apply (card_le_card _).trans t
  intro i hi
  obtain ⟨hi,e⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨short_endpoint board.valid h (mem_filter.mpr ⟨hi,.inr (by omega)⟩),e⟩

def sepProper (j : ℤ) (t r : ℕ) : ℝ :=
  if t = 0 then (4:ℝ)^r / (Nat.choose (2*r-j.toNat) r : ℝ) else 0

def shortWeight (j : ℤ) (t r : ℕ) : ℝ := if t = 2 ∨ r < j.toNat then 1 else 0

lemma pointwise_proper (board : Board A) (h : (helpers A b a).card = j.toNat)
    (pos : 1 ≤ j) :
    properHigh A b a ≤ helperLimit j ∧ rowWeight A (sepProper j) b a ≤ 1 := by
  have sub := proper_interior A b a
  constructor
  · rw [properHigh, rowWeight_ones A b a (fun t _ => t = 0)]
    exact (rMass_mono sub).trans (interior_bound board h pos)
  · unfold sepProper
    rw [rowWeight_filter A b a (fun t _ => t = 0)
      (fun _ r => (4:ℝ)^r / (Nat.choose (2*r-j.toNat) r : ℝ))]
    exact common_Q_separation board
      (show properRows A b a ⊆ higher A b a from filter_subset ..) (helpers A b a) h
      (fun i hi => interior_helpers board.valid b a i (sub hi))

lemma pointwise_joint (board : Board A) (h : (helpers A b a).card = j.toNat)
    (pos : 1 ≤ j) :
    rowWeight A (shortWeight j) b a ≤ 9/64 ∧ totalHigh A b a ≤ 9/64 + helperLimit j := by
  have g := endpoint_bound board b a
  constructor
  · rw [show shortWeight j = (fun t r => if t = 2 ∨ r < j.toNat then 1 else 0) by rfl,
      rowWeight_ones A b a (fun t r => t = 2 ∨ r < j.toNat)]
    exact (rMass_mono (short_endpoint board.valid h)).trans g
  · rw [totalHigh_mass,rMass, ← sum_filter_add_sum_filter_not
      (higher A b a) (fun i => a ∈ i.2)]
    exact add_le_add g (interior_bound board h pos)

end
end FormalExchange
