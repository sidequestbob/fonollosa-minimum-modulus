import Research

/-! The literal coefficient formulation of Fonollosa's problem.
Section 2 of arXiv:2607.08366v2 enumerates an n-element set by its residues.
The coefficient condition itself forces injectivity, so it suffices to
quantify over all functions on Fin n. -/
namespace Research.Modulus
open Finset
variable {n M : ℕ} {f : Fin n → ZMod M}

/-- The size-n multiplicity vector with the prescribed sum must be all ones. -/
def CoefficientCriterion (f : Fin n → ZMod M) : Prop :=
  ∀ m : Fin n → ℕ, (∑ i, m i) = n →
    (∑ i, m i • f i) = (∑ i, f i) → ∀ i, m i = 1

theorem coefficient_tuple (f : Fin n → ZMod M) :
    CoefficientCriterion f ↔ tupleValid f := Iff.rfl

/-- If two indexed residues coincide, changing their multiplicities from
(1,1) to (0,2) preserves the length and the sum. -/
theorem CoefficientCriterion.injective (h : CoefficientCriterion f) : Function.Injective f := by
  intro i j he
  by_contra hne
  let m := fun k : Fin n => if k=i then 0 else if k=j then 2 else 1
  have move (k : Fin n) : m k + (if k=i then 1 else 0) = 1 + (if k=j then 1 else 0) := by
    unfold m
    split_ifs <;> first | rfl | grind
  have size := sum_congr (s₁:=univ) rfl (fun k _ => move k)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] at size
  have value := sum_congr (s₁:=univ) rfl (fun k _ => congrArg (fun r : ℕ => r • f k) (move k))
  simp only [add_nsmul,ite_smul,one_smul,zero_smul,sum_add_distrib,sum_ite_eq',
    mem_univ,if_true,he] at value
  have hi := h m (Nat.add_right_cancel size) (add_right_cancel value) i
  simp [m] at hi

theorem coefficient_iff (f : Fin n → ZMod M) :
    CoefficientCriterion f ↔ Function.Injective f ∧ Valid (univ.image f) := by
  classical
  constructor
  · intro h
    have hf := h.injective
    refine ⟨hf,fun m hs hv a ha => ?_⟩
    rw [sum_image hf.injOn,card_image_of_injective _ hf,card_univ,Fintype.card_fin] at hs
    rw [sum_image hf.injOn,sum_image hf.injOn] at hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact h (fun i => m (f i)) hs hv i
  · rintro ⟨hf,h⟩ m hs hv i
    let g : ZMod M → ℕ := Function.extend f m (fun _ => 0)
    have hg (j : Fin n) : g (f j) = m j := hf.extend_apply m (fun _ => 0) j
    rw [← hg]
    refine h g ?_ ?_ _ (mem_image_of_mem f (mem_univ i))
    · rw [sum_image hf.injOn,card_image_of_injective _ hf,card_univ,Fintype.card_fin]
      simpa only [hg] using hs
    · rw [sum_image hf.injOn,sum_image hf.injOn]
      simpa only [hg] using hv

theorem tupleValid_iff_image (f : Fin n → ZMod M) :
    tupleValid f ↔ Function.Injective f ∧ Valid (univ.image f) := coefficient_iff f

theorem coefficient_equiv (n M : ℕ) :
    (∃ f : Fin n → ZMod M, CoefficientCriterion f) ↔
      ∃ A : Finset (ZMod M), A.card = n ∧ Valid A := by
  classical
  constructor
  · rintro ⟨f,h⟩
    exact ⟨univ.image f,by rw [card_image_of_injective _ h.injective,card_univ,Fintype.card_fin],
      ((coefficient_iff f).mp h).2⟩
  · rintro ⟨A,hcard,hA⟩
    let e : Fin n ≃ ↥A := (Fintype.equivFinOfCardEq (α:=↥A) (by simpa using hcard)).symm
    let f : Fin n → ZMod M := fun i => (e i).val
    have hf : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
    have himage : univ.image f = A := by
      ext a
      constructor
      · intro h
        obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact (e i).property
      · intro ha
        obtain ⟨i,hi⟩ := e.surjective (⟨a,ha⟩ : ↥A)
        exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
    exact ⟨f,(coefficient_iff f).mpr ⟨hf,by rwa [himage]⟩⟩

theorem tupleValid_equiv (n M : ℕ) :
    (∃ f : Fin n → ZMod M, tupleValid f) ↔
      ∃ A : Finset (ZMod M), A.card = n ∧ Valid A := coefficient_equiv n M

/-- For n ≥ 2 even a positive-modulus formulation already excludes M=1. -/
theorem CoefficientCriterion.two_le (h : CoefficientCriterion f) (hn : 2 ≤ n) (hm : 0 < M) :
    2 ≤ M := by
  let _ : NeZero M := ⟨hm.ne'⟩
  have hh := Fintype.card_le_of_injective f h.injective
  rw [Fintype.card_fin,ZMod.card] at hh
  exact hn.trans hh

/-- The project formulation and the original obstruction to smaller moduli,
expressed solely using indexed coefficients. -/
theorem minimum_coefficient_iff :
    MinimumConjecture ↔
      ∀ n M : ℕ, 2 ≤ n → 2 ≤ M → M < threshold n →
        ∀ f : Fin n → ZMod M, ¬CoefficientCriterion f := by
  constructor
  · intro h n M hn hm hlt f hf
    obtain ⟨A,hc,hA⟩ := (coefficient_equiv n M).mp ⟨f,hf⟩
    exact h n M hn (by omega) hlt A hc hA
  · intro h n M hn hm hlt A hc hA
    obtain ⟨f,hf⟩ := (coefficient_equiv n M).mpr ⟨A,hc,hA⟩
    exact h n M hn (hf.two_le hn hm) hlt f hf

/-- The two formulations give exactly the same set of admissible moduli. -/
theorem coefficient_moduli (n : ℕ) (hn : 2 ≤ n) :
    {M : ℕ | 2 ≤ M ∧ ∃ f : Fin n → ZMod M, CoefficientCriterion f} =
      {M : ℕ | 0 < M ∧ ∃ A : Finset (ZMod M), A.card = n ∧ Valid A} := by
  ext M
  simp only [Set.mem_ofPred_eq,← coefficient_equiv]
  exact ⟨fun ⟨hm,h⟩ => ⟨by omega,h⟩,fun ⟨hm,f,h⟩ => ⟨h.two_le hn hm,f,h⟩⟩

theorem coefficient_least_iff (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {M : ℕ | 2 ≤ M ∧ ∃ f : Fin n → ZMod M, CoefficientCriterion f} (threshold n) ↔
      IsLeast {M : ℕ | 0 < M ∧ ∃ A : Finset (ZMod M), A.card = n ∧ Valid A} (threshold n) := by
  rw [coefficient_moduli n hn]

#print axioms coefficient_iff
#print axioms coefficient_equiv
#print axioms minimum_coefficient_iff
#print axioms coefficient_least_iff
end Research.Modulus
