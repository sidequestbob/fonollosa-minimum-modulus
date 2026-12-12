import FormalReduction.LargeFees

/-!
Conservation of the transfers. The argument assumes only that the
next label is absent. In particular it does not need a separate
exception for an orbit that terminates at zero.
-/

namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S : Cube E}

/-- A primary move with no deletion forces the next label. -/
theorem Moves.primary_sends (m : Moves A E g f r) (absent : 16*g ∉ A)
    (active : r S ∈ primary) : 0 < p f S := by
  by_contra! h
  have none : removed f S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have size := added_card f S
  rw [m.change] at size
  have delta := (difference f S).trans (m.step S)
  rw [none,empty_val,Multiset.sum_zero,sub_zero] at delta
  have hit (x : ZMod N) (hx : x ∈ [g,2*g,4*g,8*g]) (eq : 16*g = x) : False :=
    absent (eq.symm ▸ m.inside x hx)
  rcases (primary_facts _ active).2.2.2.2 with neg | hi | re | mid | last
  · omega
  · rw [hi,show high.2 = 1 from rfl] at size
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (added f S).card = 1 by omega)
    have mem : x ∈ A := m.exterior (Deletion.subset (f S)
      (mem_sdiff.mp (show x ∈ added f S by rw [hx]; simp)).1)
    rw [hi,show value high = 16 by decide,hx] at delta
    have e : x = 16*g := by simpa [zsmul_eq_mul] using delta
    exact absent (e ▸ mem)
  · rw [re,show red.2 = 0 from rfl] at size
    have empty := card_eq_zero.mp (show (added f S).card = 0 by omega)
    rw [empty,empty_val,Multiset.sum_zero,re,show value red = 12 by decide] at delta
    have eq : 0 = 12*g := by simpa [zsmul_eq_mul] using delta
    exact hit (4*g) (by simp) (by linear_combination -eq)
  · rw [mid] at size
    dsimp at size
    have empty := card_eq_zero.mp (show (added f S).card = 0 by omega)
    rw [empty,empty_val,Multiset.sum_zero,mid] at delta
    have eq : 0 = 14*g := by norm_num [value,zsmul_eq_mul] at delta; exact delta
    exact hit (2*g) (by simp) (by linear_combination -eq)
  · rw [last] at size
    dsimp at size
    have empty := card_eq_zero.mp (show (added f S).card = 0 by omega)
    rw [empty,empty_val,Multiset.sum_zero,last] at delta
    have eq : 0 = 15*g := by norm_num [value,zsmul_eq_mul] at delta; exact delta
    exact hit g (by simp) (by linear_combination -eq)

def firstSet (r : Cube E → Step) : Finset (Cube E) :=
  univ.filter (fun S => r S ∈ primary)

def secondSet (f : Cube E → Cube E) (r : Cube E → Step) : Finset (Cube E) :=
  univ.filter (fun S => Secondary (r S) ∧ 0 < p f S)

theorem first_eligible (hs : S ∈ senders f (firstSet r) R) : Eligible f r R S := by
  obtain ⟨mem,send⟩ := mem_filter.mp hs
  exact ⟨(mem_filter.mp mem).2,send⟩

theorem second_eligible (hs : S ∈ senders f (secondSet f r) R) :
    Secondary (r S) ∧ R ∈ receivers f S := by
  obtain ⟨mem,send⟩ := mem_filter.mp hs
  exact ⟨(mem_filter.mp mem).2.1,send⟩

theorem Moves.boost_le (m : Moves A E g f r) (R : Cube E) :
    (boost (r R) (senders f (firstSet r) R).card : ℚ) ≤
      if R ∈ secondSet f r then 1 else 0 := by
  unfold boost
  split
  · rename_i h
    have pos := m.boost_pos (D := senders f (firstSet r) R)
      (fun _ hs => first_eligible hs) h.1 h.2
    have mem : R ∈ secondSet f r := mem_filter.mpr ⟨mem_univ _,h.1,pos⟩
    rw [if_pos mem,Nat.cast_one]
  · rw [Nat.cast_zero]
    split <;> norm_num

/-- Incoming weight at each mask is at most its gap cost plus
the two kinds of outgoing weight. -/
theorem Moves.local_balance (m : Moves A E g f r) (inj : DoubleInj A) (R : Cube E) :
    (∑ S ∈ senders f (firstSet r) R, fee (r S) (p f S)) +
    (∑ S ∈ senders f (secondSet f r) R, (1 : ℚ) / p f S) ≤
    (cost (r R) : ℚ) + weight (r R) + (if R ∈ secondSet f r then 1 else 0) := by
  have first := m.primary_fees inj (D := senders f (firstSet r) R) (fun _ hs => first_eligible hs)
  have second := m.secondary_fees (D := senders f (secondSet f r) R) (fun _ hs => second_eligible hs)
  have bump := m.boost_le R
  unfold budget allowance at first
  by_cases h : 16 ≤ cost (r R)
  · rw [if_pos h] at first second
    push_cast at first
    linarith
  · rw [if_neg h] at first second
    push_cast at first
    linarith

/-- All sent weights cancel, leaving nonnegative total gap cost. -/
theorem Moves.nonnegative_cost (m : Moves A E g f r) (inj : DoubleInj A)
    (absent : 16*g ∉ A) : 0 ≤ ∑ S, cost (r S) := by
  have total := sum_le_sum (s := univ) (fun R _ => m.local_balance inj R)
  have first := transfer f (firstSet r) (fun S => (weight (r S) : ℚ))
    (fun _ hs => m.primary_sends absent (mem_filter.mp hs).2)
  have second := transfer f (secondSet f r) (fun _ => (1 : ℚ))
    (fun _ hs => (mem_filter.mp hs).2.2)
  have zero : ∑ S ∈ firstSet r, (weight (r S) : ℚ) = ∑ S, (weight (r S) : ℚ) := by
    rw [firstSet,sum_filter]
    apply sum_congr rfl
    intro S _
    split
    · rfl
    · rw [weight_off (by assumption),Nat.cast_zero]
  have ones : ∑ S, (if S ∈ secondSet f r then (1 : ℚ) else 0) =
      ∑ _S ∈ secondSet f r, (1 : ℚ) := by rw [sum_ite_mem,univ_inter]
  simp only [sum_add_distrib,fee] at total
  rw [first,second,zero,ones] at total
  have le : (0 : ℚ) ≤ ∑ S, (cost (r S) : ℚ) := by linarith
  exact_mod_cast le

end Research.Modulus.Path

#print axioms Research.Modulus.Path.Moves.nonnegative_cost
