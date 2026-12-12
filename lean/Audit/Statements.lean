import Fonollosa

/-!
Independent statement checks for Fonollosa, arXiv:2607.08366v2.
This module deliberately does not import the Formal Conjectures declaration.
-/

namespace StatementReferee
open Finset

variable {n M : ℕ}

def bound (n : ℕ) : ℕ := 2 ^ n - 2 ^ (Nat.log 2 n)

def UniqueSum (S : Finset (ZMod M)) : Prop :=
  ∀ c : ZMod M → ℕ, (∑ x ∈ S, c x) = #S →
    (∑ x ∈ S, (c x : ZMod M) * x) = (∑ x ∈ S, x) →
    ∀ x ∈ S, c x = 1

/-- Direct type check of the public lower bound. No conversion tactic is used. -/
theorem publicLowerBound :
    ∀ n M : ℕ, 2 ≤ n → 0 < M → M < bound n →
      ∀ S : Finset (ZMod M), #S = n → ¬ UniqueSum S :=
  Fonollosa.min_modulus

theorem explicitRival (hn : 2 ≤ n) (hm : 0 < M) (lt : M < bound n)
    (S : Finset (ZMod M)) (size : #S = n) :
    ∃ c : ZMod M → ℕ, (∑ x ∈ S, c x) = n ∧
      (∑ x ∈ S, (c x : ZMod M) * x) = (∑ x ∈ S, x) ∧ ∃ x ∈ S, c x ≠ 1 := by
  have h := publicLowerBound n M hn hm lt S size
  simpa [UniqueSum, size] using h

theorem allOnes (S : Finset (ZMod M)) :
    (∑ _x ∈ S, (1 : ℕ)) = #S ∧
    (∑ x ∈ S, ((1 : ℕ) : ZMod M) * x) = (∑ x ∈ S, x) := by simp

theorem validity (S : Finset (ZMod M)) :
    UniqueSum S ↔ Research.Modulus.Valid S := by
  simp only [UniqueSum, Research.Modulus.Valid, nsmul_eq_mul]

theorem exactMinimum (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {M : ℕ | 0 < M ∧ ∃ S : Finset (ZMod M), #S = n ∧ UniqueSum S}
      (bound n) := by
  simp only [validity]
  exact Fonollosa.least_modulus n hn

theorem floorCheck (hn : 2 ≤ n) :
    2 ^ Nat.log 2 n ≤ n ∧ n < 2 ^ (Nat.log 2 n + 1) ∧
    bound n + 2 ^ Nat.log 2 n = 2 ^ n ∧ bound n < 2 ^ n := by
  have lo := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hlt : 2 ^ Nat.log 2 n < 2 ^ n := lo.trans_lt Nat.lt_two_pow_self
  exact ⟨lo, hi, Nat.sub_add_cancel hlt.le, Nat.sub_lt (by positivity) (by positivity)⟩

/-- Ordinary natural representatives, integer-valued counts and natural congruence. -/
def Paper (M : ℕ) (a : Fin n → ℕ) : Prop :=
  ∀ k : Fin n → ℕ, (∑ i, k i) = n →
    ((∑ i, k i * a i) ≡ (∑ i, a i) [MOD M]) → ∀ i, k i = 1

theorem castComparison (a k : Fin n → ℕ) :
    ((∑ i, k i * a i) ≡ (∑ i, a i) [MOD M]) ↔
      (∑ i, (k i : ZMod M) * (a i : ZMod M)) = (∑ i, (a i : ZMod M)) := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_sum, Nat.cast_mul]

theorem paperCriterion (a : Fin n → ℕ) :
    Paper M a ↔
      ∀ k : Fin n → ℕ, (∑ i, k i) = n →
      (∑ i, k i • (a i : ZMod M)) = (∑ i, (a i : ZMod M)) → ∀ i, k i = 1 := by
  simp only [Paper, castComparison, nsmul_eq_mul]

/-- The indexed export tested with unrestricted natural representatives. -/
theorem indexedMinimum (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {M : ℕ | 2 ≤ M ∧ ∃ a : Fin n → ℕ, Paper M a} (bound n) := by
  have original :
      IsLeast {M : ℕ | 2 ≤ M ∧ ∃ f : Fin n → ZMod M,
        ∀ k : Fin n → ℕ, (∑ i, k i) = n →
          (∑ i, k i • f i) = (∑ i, f i) → ∀ i, k i = 1} (bound n) :=
    Fonollosa.minimum_modulus n hn
  obtain ⟨⟨hm, f, hf⟩, minimal⟩ := original
  have : NeZero (bound n) := ⟨by omega⟩
  refine ⟨⟨hm, fun i => (f i).val, (paperCriterion _).mpr ?_⟩, ?_⟩
  · intro k len total
    apply hf k len
    simpa only [ZMod.natCast_zmod_val] using total
  · rintro M ⟨hm', a, ha⟩
    exact minimal ⟨hm', fun i => (a i : ZMod M), (paperCriterion a).mp ha⟩

/-- Convert between a sorted list of natural representatives and the public set
predicate directly, independently of the project's coefficient conversion. -/
theorem paperSet (a : Fin n → ℕ) (sorted : StrictMono a) (small : ∀ i, a i < M) :
    Paper M a ↔ UniqueSum (univ.image (fun i => (a i : ZMod M))) := by
  let f : Fin n → ZMod M := fun i => (a i : ZMod M)
  have inj : Function.Injective f := by
    intro i j e
    apply sorted.injective
    simpa only [f, ZMod.val_cast_of_lt (small i), ZMod.val_cast_of_lt (small j)]
      using congrArg ZMod.val e
  change Paper M a ↔ UniqueSum (univ.image f)
  simp only [UniqueSum, sum_image inj.injOn, card_image_of_injective _ inj, card_univ,
             Fintype.card_fin]
  constructor
  · intro h c count eq x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact h (fun j => c (f j)) count ((castComparison a _).mpr eq) i
  · intro h k count eq i
    let c : ZMod M → ℕ := Function.extend f k (fun _ => 0)
    have eval (j : Fin n) : c (f j) = k j := inj.extend_apply _ _ _
    rw [← eval]
    apply h c _ _ _ (mem_image_of_mem f (mem_univ i))
    · simpa only [eval] using count
    · simpa only [eval, f] using (castComparison a k (M := M)).mp eq

def powersMinusOne (n M : ℕ) : Finset (ZMod M) :=
  (range n).image (fun i => ((2 ^ i - 1 : ℕ) : ZMod M))

theorem translatePowers (n M : ℕ) :
    Research.Modulus.AffineEquivalent (Research.Modulus.binaryCoins n M)
      (powersMinusOne n M) := by
  refine ⟨1, -1, isUnit_one, ?_⟩
  rw [Research.Modulus.binaryCoins, image_image, powersMinusOne]
  apply image_congr
  intro i _
  simp only [Function.comp_apply, one_mul, Nat.cast_sub (Nat.one_le_pow i 2 (by decide)),
             Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_add_neg]

theorem canonicalAttainment (n : ℕ) (hn : 2 ≤ n) :
    StrictMono (fun i : Fin n => 2 ^ i.val - 1 : Fin n → ℕ) ∧
    (∀ i : Fin n, 2 ^ i.val - 1 < bound n) ∧
    Paper (bound n) (fun i : Fin n => 2 ^ i.val - 1) := by
  let a : Fin n → ℕ := fun i => 2 ^ i.val - 1
  obtain ⟨lo, _, gap, _⟩ := floorCheck hn
  have large := Research.Modulus.large_binary_modulus gap
    (Nat.log_lt_self 2 (show n ≠ 0 by omega))
  have sorted : StrictMono a := by
    intro i j h
    have pos := Nat.one_le_pow i.val 2 (by decide)
    have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) (show i.val < j.val from h)
    dsimp [a]
    omega
  have small : ∀ i, a i < bound n := by
    intro i
    have pos := Nat.one_le_pow i.val 2 (by decide)
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show i.val ≤ n-1 by omega)
    dsimp [a]
    omega
  refine ⟨sorted, small, (paperSet a sorted small).mpr ?_⟩
  have eq : univ.image (fun i => (a i : ZMod (bound n))) = powersMinusOne n (bound n) := by
    ext x
    simp only [mem_image, mem_univ, true_and, powersMinusOne, mem_range, a]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.isLt, hi⟩, fun ⟨j, hj, he⟩ => ⟨⟨j, hj⟩, he⟩⟩
  rw [eq, validity]
  exact (translatePowers n _).valid (Research.Modulus.valid_binary_of_deficit hn gap lo)

/-- Literal §2 domain, sorted distinct canonical residues, and full attainment. -/
theorem paperMinimum (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {M : ℕ | 2 ≤ M ∧ ∃ a : Fin n → ℕ, StrictMono a ∧
      (∀ i, a i < M) ∧ Paper M a} (bound n) := by
  have h := indexedMinimum n hn
  refine ⟨⟨h.1.1, _, canonicalAttainment n hn⟩, ?_⟩
  rintro M ⟨hm, a, _, _, ha⟩
  exact h.2 ⟨hm, a, ha⟩

/-- No coefficient convention remains in this formulation. The support may be
a proper subset of the set of residues, and repetitions are unrestricted. -/
theorem multisetMinimum (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {M : ℕ | 2 ≤ M ∧ ∃ S : Finset (ZMod M), #S = n ∧
      ∃! t : Multiset (ZMod M), t.card = n ∧ t.toFinset ⊆ S ∧ t.sum = S.val.sum}
      (bound n) := by
  obtain ⟨⟨_, S, size, valid⟩, minimal⟩ := exactMinimum n hn
  refine ⟨⟨(indexedMinimum n hn).1.1, S, size,
    S.val, ⟨size, by simp, rfl⟩, ?_⟩, ?_⟩
  · rintro t ⟨len, support, sum⟩
    exact Research.Modulus.word_eq_of_valid ((validity _).mp valid)
      (fun x hx => support (Multiset.mem_toFinset.mpr hx)) (len.trans size.symm) sum
  · rintro M ⟨hm, A, ha, unique⟩
    refine minimal ⟨by omega, A, ha, (validity _).mpr ?_⟩
    apply Research.Modulus.valid_of_words
    intro t support len sum
    exact unique.unique
      ⟨len.trans ha, fun x hx => support x (Multiset.mem_toFinset.mp hx), sum⟩
      ⟨ha, by simp, rfl⟩

/-- Give actual invertible parameters and send the prototype to the given set. -/
def Orbit (S B : Finset (ZMod M)) : Prop :=
  ∃ (u : (ZMod M)ˣ) (b : ZMod M), S = B.image (fun x => (u : ZMod M) * x + b)

theorem orbitCriterion (S B : Finset (ZMod M)) :
    Orbit S B ↔ Research.Modulus.AffineEquivalent S B := by
  constructor
  · rintro ⟨u, b, eq⟩
    exact Research.Modulus.AffineEquivalent.symm ⟨u, b, u.isUnit, eq.symm⟩
  · intro h
    obtain ⟨u, b, ⟨v, rfl⟩, eq⟩ := h.symm
    exact ⟨v, b, eq.symm⟩

def extra (n M : ℕ) : Finset (ZMod M) :=
  insert ((M / 2 : ℕ) : ZMod M)
    ((range (n - 1)).image (fun i => (2 : ZMod M) ^ (i + 1)))

theorem extraCriterion (S : Finset (ZMod M)) (hn : 6 ≤ #S) :
    Research.Modulus.EvenException S ↔
      Even (#S) ∧ M + 2 = 2 ^ #S ∧ Orbit S (extra (#S) M) := by
  have twice : 2 ^ #S = 2 ^ (#S - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ #S)]
  have eq : extra (#S) M = insert ((M / 2 : ℕ) : ZMod M)
      (Research.Modulus.evenCycle (#S - 1) M) := by
    ext x
    simp only [extra, mem_insert, mem_image, mem_range, Research.Modulus.mem_evenCycle]
  rw [eq, orbitCriterion]
  constructor
  · rintro ⟨even, h, mh, hh, aff⟩
    rw [show M / 2 = h by omega]
    exact ⟨even, by omega, aff⟩
  · rintro ⟨even, gap, aff⟩
    exact ⟨even, M / 2, by omega, by omega, aff⟩

theorem ordinaryCriterion (S : Finset (ZMod M)) :
    Research.Modulus.BinaryForm S ↔
      (∃ j : ℕ, 2 ^ j ≤ #S ∧ M + 2 ^ j = 2 ^ #S) ∧
      Orbit S (powersMinusOne (#S) M) := by
  rw [orbitCriterion]
  constructor
  · rintro ⟨j, _, eq, small, aff⟩
    exact ⟨⟨j, small, eq⟩, aff.trans (translatePowers _ _)⟩
  · rintro ⟨⟨j, small, eq⟩, aff⟩
    have strict : j < 2 ^ j := Nat.lt_two_pow_self
    exact ⟨j, strict.trans_le small, eq, small, aff.trans (translatePowers _ _).symm⟩

/-- Classification with no project-specific predicate, in the coordinates of the paper. -/
theorem classification (S : Finset (ZMod M)) (hm : 0 < M) (hn : 6 ≤ #S)
    (lt : M < 2 ^ #S) :
    UniqueSum S ↔
      ((∃ j : ℕ, 2 ^ j ≤ #S ∧ M + 2 ^ j = 2 ^ #S) ∧
        Orbit S (powersMinusOne (#S) M)) ∨
      (Even (#S) ∧ M + 2 = 2 ^ #S ∧ Orbit S (extra (#S) M)) := by
  rw [validity, Fonollosa.classification hm hn lt, ordinaryCriterion, extraCriterion S hn]

theorem atMinimum (hn : 6 ≤ n) (S : Finset (ZMod (bound n))) (size : #S = n) :
    UniqueSum S ↔ Orbit S (powersMinusOne n (bound n)) := by
  obtain ⟨lo, _, gap, lt⟩ := floorCheck (n := n) (by omega)
  have pos := (exactMinimum n (by omega)).1.1
  have h := classification S pos (by omega) (by rwa [size])
  rw [size] at h
  have log : 2 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (by norm_num; omega)
  have large := Nat.pow_le_pow_right (by decide : 0 < 2) log
  rw [h]
  constructor
  · rintro (⟨_, aff⟩ | ⟨_, eq, _⟩)
    · exact aff
    · omega
  · exact fun aff => Or.inl ⟨⟨_, lo, gap⟩, aff⟩

/-- Every allowed deficit occurs and there are no other admissible moduli in range. -/
theorem spectrum (hn : 6 ≤ n) (hm : 0 < M) (short : M < 2 ^ n) :
    (∃ S : Finset (ZMod M), #S = n ∧ UniqueSum S) ↔
      ∃ j : ℕ, 2 ^ j ≤ n ∧ M + 2 ^ j = 2 ^ n := by
  constructor
  · rintro ⟨S, rfl, valid⟩
    rcases (classification S hm hn short).mp valid with ⟨gap, _⟩ | ⟨_, gap, _⟩
    · exact gap
    · exact ⟨1, by omega, by simpa⟩
  · rintro ⟨j, small, eq⟩
    have strict := lt_of_lt_of_le (Nat.lt_two_pow_self (n := j)) small
    have large := Research.Modulus.large_binary_modulus eq strict
    exact ⟨Research.Modulus.binaryCoins n M,
      Research.Modulus.binaryCoins_card_of_large large,
      (validity _).mpr (Research.Modulus.valid_binary_of_deficit (by omega) eq small)⟩

/-- 61 exceeds the minimum of 60. The classification still excludes it. -/
theorem impossible61 (S : Finset (ZMod 61)) (size : #S = 6) : ¬ UniqueSum S := by
  intro h
  have how := (classification S (by decide) (by omega) (by rw [size]; decide)).mp h
  rw [size] at how
  rcases how with ⟨⟨j, _, eq⟩, _⟩ | ⟨_, eq, _⟩
  · by_cases small : j ≤ 1
    · have le := Nat.pow_le_pow_right (by decide : 0 < 2) small
      omega
    · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ j by omega)
      omega
  · omega

def B62 : Finset (ZMod 62) := {1, 2, 4, 8, 16, 32}
def E62 : Finset (ZMod 62) := {2, 4, 8, 16, 32, 31}

/-- The two branches are genuine, even at the smallest classified even size. -/
theorem bothAt62 :
    #B62 = 6 ∧ #E62 = 6 ∧ UniqueSum B62 ∧ UniqueSum E62 ∧ ¬ Orbit B62 E62 := by
  have sb : #B62 = 6 := by decide +kernel
  have se : #E62 = 6 := by decide +kernel
  refine ⟨sb, se, ?_, ?_, ?_⟩
  · apply (classification B62 (by decide) (by omega) (by rw [sb]; decide)).mpr
    rw [sb]
    exact Or.inl ⟨⟨1, by decide, by decide⟩, 1, 1, by decide +kernel⟩
  · apply (classification E62 (by decide) (by omega) (by rw [se]; decide)).mpr
    rw [se]
    exact Or.inr ⟨⟨3, rfl⟩, by decide, 1, 0, by decide +kernel⟩
  · intro aff
    have inj : Research.Modulus.DoubleInj E62 := by
      change ∀ x ∈ E62, ∀ y ∈ E62, x + x = y + y → x = y
      decide +kernel
    have forced := ((orbitCriterion _ _).mp aff).symm.doubleInj inj
    have absurd : (1 : ZMod 62) = 32 :=
      forced (by decide : (1 : ZMod 62) ∈ B62) (by decide : (32 : ZMod 62) ∈ B62)
        (by decide)
    exact (by decide : (1 : ZMod 62) ≠ 32) absurd

def S30 : Finset (ZMod 30) := {0, 1, 3, 15, 25}

set_option maxHeartbeats 1500000 in
/-- The size restriction matters. This valid size-five example has neither shape. -/
theorem boundaryFive :
    #S30 = 5 ∧ UniqueSum S30 ∧ ¬ Orbit S30 (powersMinusOne 5 30) ∧ ¬ Even (#S30) := by
  have size : #S30 = 5 := by decide +kernel
  refine ⟨size, ?_, ?_, by rw [size]; decide⟩
  · intro c len total x hx
    rw [size] at len
    have h0 : (0 : ZMod 30) ∉ ({1, 3, 15, 25} : Finset (ZMod 30)) := by decide
    have h1 : (1 : ZMod 30) ∉ ({3, 15, 25} : Finset (ZMod 30)) := by decide
    have h3 : (3 : ZMod 30) ∉ ({15, 25} : Finset (ZMod 30)) := by decide
    have h15 : (15 : ZMod 30) ∉ ({25} : Finset (ZMod 30)) := by decide
    simp only [S30, sum_insert h0, sum_insert h1, sum_insert h3, sum_insert h15,
      sum_singleton] at len total
    have hmod : (c 1 + (c 3 * 3 + (c 15 * 15 + c 25 * 25))) % 30 = 44 % 30 := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      norm_num at total ⊢
      exact total
    have enumerate : ∀ a b d e : Fin 6,
        a.val + (b.val + (d.val + e.val)) ≤ 5 →
        (a.val + (b.val * 3 + (d.val * 15 + e.val * 25))) % 30 = 44 % 30 →
        a.val = 1 ∧ b.val = 1 ∧ d.val = 1 ∧ e.val = 1 := by decide +kernel
    have only : c 1 = 1 ∧ c 3 = 1 ∧ c 15 = 1 ∧ c 25 = 1 :=
      enumerate ⟨c 1, by omega⟩ ⟨c 3, by omega⟩ ⟨c 15, by omega⟩ ⟨c 25, by omega⟩
        (show c 1 + (c 3 + (c 15 + c 25)) ≤ 5 by omega) hmod
    simp only [S30, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  · have no : ∀ b ∈ S30, ∀ c ∈ S30,
        S30 ≠ (powersMinusOne 5 30).image (fun x => (c - b) * x + b) := by
      decide +kernel
    rintro ⟨u, b, eq⟩
    have hb : b ∈ S30 := by
      rw [eq]
      exact mem_image.mpr ⟨0, by decide +kernel, by simp⟩
    have hc : (u : ZMod 30) + b ∈ S30 := by
      rw [eq]
      exact mem_image.mpr ⟨1, by decide +kernel, by simp⟩
    apply no b hb _ hc
    simpa only [add_sub_cancel_right] using eq

#print axioms Fonollosa.injective_classification
#print axioms Fonollosa.classification
#print axioms Fonollosa.lower_bound
#print axioms Fonollosa.min_modulus
#print axioms Fonollosa.least_modulus
#print axioms Fonollosa.minimum_modulus
#print axioms Fonollosa.eleven

#print axioms publicLowerBound
#print axioms explicitRival
#print axioms allOnes
#print axioms exactMinimum
#print axioms floorCheck
#print axioms indexedMinimum
#print axioms paperSet
#print axioms canonicalAttainment
#print axioms paperMinimum
#print axioms multisetMinimum
#print axioms classification
#print axioms atMinimum
#print axioms spectrum
#print axioms impossible61
#print axioms bothAt62
#print axioms boundaryFive

end StatementReferee
