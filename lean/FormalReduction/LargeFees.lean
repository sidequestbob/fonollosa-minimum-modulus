import FormalReduction.LocalFees

/-!
Large groups of siblings are handled without an enumeration. The
negative-gain type (13,-1) is charged at most one as a group. For
the other types we use two versions of the per-sender estimate,
according as this special group is empty or nonempty.
-/

namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S : Cube E}
    {D : Finset (Cube E)}

theorem send_pos (h : R ∈ receivers f S) : 0 < p f S := by
  obtain ⟨_,send⟩ := sends_iff.mp h
  exact send.pos

theorem Moves.forced_additions (m : Moves A E g f r)
    (send : ∀ S ∈ D, R ∈ receivers f S)
    (hs : S ∈ D) (forced : ∀ T ∈ D, Test (r S) (r T)) :
    (D.card : ℤ)-1 ≤ p f S + (r S).2 := by
  obtain ⟨index,h,inj⟩ := sibling_indices send
  rw [← m.change]
  exact sibling_bound index h inj hs (Subset.refl _) fun T ht st =>
    m.sibling (h S hs) (h T ht) st (forced T ht)

/-- Total contribution of a pure (13,-1) group is at most one. -/
theorem Moves.low_fees (m : Moves A E g f r)
    (family : ∀ S ∈ D, Eligible f r R S) (all : ∀ S ∈ D, r S = low) :
    (∑ S ∈ D, fee (r S) (p f S)) ≤ 1 := by
  rw [← Nat.cast_one (R := ℚ)]
  apply reciprocal_cap D (fun S => weight (r S)) (p f) le_rfl
  · exact fun S hs => send_pos (family _ hs).2
  intro S hs
  have le := m.forced_additions (fun T ht => (family _ ht).2) hs
    (fun T ht => by rw [all _ hs,all _ ht]; exact test_self _)
  rw [all _ hs,show low.2 = -1 from rfl] at le
  rw [all _ hs,show weight low = 1 by decide,mul_one,one_mul]
  omega

/-- At least four siblings. Seven units suffice when gain one is
absent, and eight suffice in general. -/
theorem large_item {a : Step} {k d C : ℕ} (prim : a ∈ primary)
    (many : 4 ≤ k) (den : (k : ℤ)-1 ≤ d + a.2) (cap : 7 ≤ C) (highCap : a = high → 8 ≤ C) :
    k * weight a ≤ C*d ∧ (k-1) * weight a ≤ (C-1)*d := by
  by_cases h : a = high
  · have hc := highCap h
    rw [h,show high.2 = 1 from rfl] at den
    rw [h,show weight high = 4 by decide]
    exact ⟨(show k*4 ≤ 8*d by omega).trans (Nat.mul_le_mul_right d hc),
      (show (k-1)*4 ≤ 7*d by omega).trans (Nat.mul_le_mul_right d (by omega))⟩
  have facts := primary_facts a prim
  have neg := facts.2.2.1.resolve_left h
  exact ⟨(Nat.mul_le_mul_left k facts.1).trans
      ((show k*5 ≤ 7*d by omega).trans (Nat.mul_le_mul_right d cap)),
    (Nat.mul_le_mul_left (k-1) facts.1).trans
      ((show (k-1)*5 ≤ 6*d by omega).trans (Nat.mul_le_mul_right d (by omega)))⟩

theorem Moves.large_fees (m : Moves A E g f r)
    (family : ∀ S ∈ D, Eligible f r R S) (many : 4 ≤ D.card) :
    (∑ S ∈ D, fee (r S) (p f S)) ≤ budget (r R) D.card := by
  have table (S) (hs : S ∈ D) : (largeCap (r S) : ℚ) ≤ budget (r R) D.card :=
    (((m.fits R).2 _ (family _ hs).1 (m.allowed (family _ hs))).2.1).trans
      (budget_mono _ many)
  have pay (S) (hs : S ∈ D) := send_pos (family _ hs).2
  by_cases all : ∀ S ∈ D, r S = low
  · obtain ⟨S,hs⟩ := card_pos.mp (by omega : 0 < D.card)
    have h := table S hs
    rw [all _ hs,show largeCap low = 1 by decide,Nat.cast_one] at h
    exact (m.low_fees family all).trans h
  push Not at all
  obtain ⟨S,hs,diff⟩ := all
  let C : ℕ := if ∃ T ∈ D, r T = high then 8 else 7
  have cap : 7 ≤ C := by unfold C; split <;> omega
  have hcap (T) (ht : T ∈ D) (eq : r T = high) : 8 ≤ C := by
    exact le_of_eq (if_pos (show ∃ T ∈ D, r T = high from ⟨T,ht,eq⟩)).symm
  have base : (C : ℚ) ≤ budget (r R) D.card := by
    unfold C
    split
    · rename_i h
      obtain ⟨T,ht,eq⟩ := h
      have h := table T ht
      rwa [eq,show largeCap high = 8 by decide] at h
    · rename_i h
      have nh : r S ≠ high := fun e => h ⟨S,hs,e⟩
      simpa [largeCap,diff,nh] using table S hs
  have item (T) (ht : T ∈ D) (ne : r T ≠ low) :
      D.card * weight (r T) ≤ C*p f T ∧ (D.card-1) * weight (r T) ≤ (C-1)*p f T := by
    have facts := primary_facts _ (family T ht).1
    have den := m.forced_additions (fun U hu => (family _ hu).2) ht
      (fun U hu => (facts.2.2.2.1.resolve_left ne) _ (family U hu).1)
    exact large_item (family T ht).1 many den cap (hcap T ht)
  let L := D.filter (fun T => r T = low)
  have sub : L ⊆ D := filter_subset _ _
  apply le_trans _ base
  by_cases zero : L = ∅
  · apply reciprocal_cap D (fun T => weight (r T)) (p f) le_rfl pay
    intro T ht
    have notin : T ∉ L := by simp [zero]
    exact (item T ht (fun e => notin (mem_filter.mpr ⟨ht,e⟩))).1
  have lo : 0 < L.card := card_pos.mpr (nonempty_iff_ne_empty.mpr zero)
  have less : (D \ L).card ≤ D.card - 1 := by
    have := card_sdiff_add_card_eq_card sub
    omega
  have lower := m.low_fees (D := L) (fun T ht => family T (sub ht))
    (fun _ ht => (mem_filter.mp ht).2)
  have other : (∑ T ∈ D \ L, fee (r T) (p f T)) ≤ ((C-1 : ℕ) : ℚ) := by
    apply reciprocal_cap _ (fun T => weight (r T)) (p f) less
      (fun _ ht => pay _ (mem_sdiff.mp ht).1)
    intro T ht
    obtain ⟨mem,notin⟩ := mem_sdiff.mp ht
    exact (item T mem (fun e => notin (mem_filter.mpr ⟨mem,e⟩))).2
  rw [← sum_sdiff sub]
  rw [Nat.cast_sub (by omega : 1 ≤ C),Nat.cast_one] at other
  linarith

theorem Moves.primary_fees (m : Moves A E g f r) (inj : DoubleInj A)
    (family : ∀ S ∈ D, Eligible f r R S) :
    (∑ S ∈ D, fee (r S) (p f S)) ≤ budget (r R) D.card := by
  rcases lt_or_ge D.card 4 with h | h
  · exact m.short_fees inj family h
  · exact m.large_fees family h

theorem Moves.secondary_fees (m : Moves A E g f r)
    (family : ∀ S ∈ D, Secondary (r S) ∧ R ∈ receivers f S) :
    (∑ S ∈ D, (1 : ℚ) / p f S) ≤ if 16 ≤ cost (r R) then 5 else 0 := by
  split
  · rw [← Nat.cast_ofNat (R := ℚ) (n := 5)]
    have send := fun S hs => (family S hs).2
    have bound (S) (hs : S ∈ D) : D.card * 1 ≤ 5 * p f S := by
      have le := m.forced_additions send hs (fun T ht => secondary_pair (family _ hs).1 (family _ ht).1)
      have := send_pos (send S hs)
      rcases (family _ hs).1 with e | e <;> rw [e] at le <;> dsimp at le <;> omega
    simpa using reciprocal_cap D (fun _ => 1) (p f) le_rfl (fun S hs => send_pos (send S hs)) bound
  · rename_i small
    have empty : D = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S hs
      obtain ⟨_,h⟩ := sends_iff.mp (family S hs).2
      exact m.receiver h ((finite_prices (m.feasible R)).2 (by omega) _ (family S hs).1)
    simp [empty]

/-- If the secondary credit is used, enough forced additions
force the receiver itself to send out one unit. -/
theorem Moves.boost_pos (m : Moves A E g f r)
    (family : ∀ S ∈ D, Eligible f r R S)
    (secondary : Secondary (r R)) (large : (r R).2 < D.card) : 0 < p f R := by
  obtain ⟨index,hi,inj⟩ := sibling_indices (fun S hs => (family S hs).2)
  have sub : D.image index ⊆ added f R := by
    intro x hx
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
    have hr := secondary_forces secondary _ (family _ hs).1 (m.allowed (family _ hs))
    exact mem_sdiff.mpr ⟨m.receiver_adds (hi _ hs) hr,(hi _ hs).outside⟩
  have le := card_le_card sub
  rw [card_image_of_injOn inj] at le
  have eq := added_card f R
  rw [m.change] at eq
  omega

end Research.Modulus.Path

#print axioms Research.Modulus.Path.Moves.primary_fees
#print axioms Research.Modulus.Path.Moves.secondary_fees
