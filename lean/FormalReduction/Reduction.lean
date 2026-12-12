import FormalReduction.EvenCycle

/-!
The unrestricted classification and lower bound follow from the
injective base theorem and precisely stated small-board facts.
These are arguments of the theorems below, never axioms.
-/

namespace Research.Modulus
open Finset

/-- A board equivalent to the first n powers at binary deficit 2^j. -/
def BinaryForm {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∃ j : ℕ, j < A.card ∧ N + 2^j = 2^A.card ∧ 2^j ≤ A.card ∧
    AffineEquivalent A (binaryCoins A.card N)

/-- The exception at even length is a binary cycle with its
involution. Using the ambient modulus in both arguments avoids casts. -/
def EvenException {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  Even A.card ∧ ∃ h : ℕ, N = 2*h ∧ h+1 = 2^(A.card-1) ∧
    AffineEquivalent A (insert (h : ZMod N) (evenCycle (A.card-1) N))

/-- The noncomputational input needed for boards of at least six
labels. At injective doubling only the odd binary cycle or the even
exception can remain. -/
def InjectiveBaseTheorem : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), 0 < N → 6 ≤ A.card → N < 2^A.card →
    Valid A → DoubleInj A →
      (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A

/-- Exactly the small-size consequences needed by the induction.
In the second line only boards with a valid six-label lift are tested. -/
def SmallReduction : Prop :=
  (∀ (N : ℕ) (A : Finset (ZMod N)), 0 < N → 2 ≤ A.card → A.card ≤ 5 →
    N < 2^A.card → Valid A → threshold A.card ≤ N) ∧
  (∀ (m : ℕ) (A : Finset (ZMod (2*m))), 0 < m → m < 32 → A.card = 6 →
    Valid A → ¬ DoubleInj A → BinaryForm (A.image (foldMap m)))

/-- If the projected board has either classified form then the
lift is binary. The exceptional alternative is terminal. -/
theorem classified_lift {m : ℕ} [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (hn : ¬ DoubleInj A) (size : 6 ≤ A.card)
    (down : BinaryForm (A.image (foldMap m)) ∨ EvenException (A.image (foldMap m))) :
    BinaryForm A := by
  obtain ⟨_,card⟩ := fold_preserves hv hn
  rcases down with ⟨j,hj,eq,_,aff⟩ | ⟨_,h,rfl,eq,aff⟩
  · obtain ⟨lifted,mod,bound⟩ := binary_lift_with_deficit hv card.symm eq hj aff
    refine ⟨j+1,by omega,?_,by omega,?_⟩
    · rwa [← card]
    · rwa [← card]
  · have hh := NeZero.pos (2*h)
    have : NeZero h := ⟨by omega⟩
    exact (even_exception_terminal hv hn eq (by omega) aff).elim

/-- Descent from any size at least six to the injective cases
and the small boundary. The last lift cannot pass through an
exceptional cycle. -/
theorem classification_of_injective_base (base : InjectiveBaseTheorem)
    (small : SmallReduction) {N : ℕ} {A : Finset (ZMod N)}
    (hN : 0 < N) (size : 6 ≤ A.card) (short : N < 2^A.card)
    (hv : Valid A) : BinaryForm A ∨ EvenException A := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases inj : DoubleInj A
    · rcases base N A hN size short hv inj with ⟨mod,aff⟩ | exc
      · exact Or.inl ⟨0,by omega,by simpa,by rw [pow_zero]; omega,aff⟩
      · exact Or.inr exc
    obtain ⟨m,rfl⟩ := even_of_not_doubleInj inj
    have hm : 0 < m := by omega
    have : NeZero m := ⟨by omega⟩
    obtain ⟨vb,card⟩ := fold_preserves hv inj
    have smallM : m < 2^(A.image (foldMap m)).card := by
      rw [← card,pow_succ] at short
      omega
    apply Or.inl
    apply classified_lift hv inj size
    by_cases six : A.card = 6
    · have eq : (A.image (foldMap m)).card = 5 := by omega
      rw [eq] at smallM
      exact Or.inl (small.2 m A hm smallM six hv inj)
    · exact ih m (by omega) hm (by omega) smallM vb

theorem threshold_of_deficit {n N j : ℕ} (eq : N + 2^j = 2^n) (bound : 2^j ≤ n) :
    threshold n ≤ N := by
  have step := Nat.le_log_of_pow_le (by decide : 1 < 2) bound
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) step
  unfold threshold
  omega

theorem threshold_of_classified {N : ℕ} {A : Finset (ZMod N)}
    (size : 2 ≤ A.card) (forms : BinaryForm A ∨ EvenException A) :
    threshold A.card ≤ N := by
  rcases forms with ⟨j,_,eq,bound,_⟩ | ⟨_,h,rfl,eq,_⟩
  · exact threshold_of_deficit eq bound
  · apply threshold_of_deficit (j := 1) _ (by simpa)
    have p : 2^A.card = 2^(A.card-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ A.card)]
    rw [p,pow_one]
    omega

/-- The full minimum conjecture as stated in Research.lean, with
the remaining input statements visible in its type. -/
theorem minimum_of_injective_base (base : InjectiveBaseTheorem)
    (small : SmallReduction) : MinimumConjecture := by
  intro n N hn hN lt A card hv
  subst n
  have short : N < 2^A.card := lt.trans_le (Nat.sub_le _ _)
  apply (not_lt_of_ge _ lt)
  by_cases size : A.card ≤ 5
  · exact small.1 N A hN hn size short hv
  · exact threshold_of_classified hn
      (classification_of_injective_base base small hN (by omega) short hv)

end Research.Modulus

#print axioms Research.Modulus.classified_lift
#print axioms Research.Modulus.classification_of_injective_base
#print axioms Research.Modulus.minimum_of_injective_base
