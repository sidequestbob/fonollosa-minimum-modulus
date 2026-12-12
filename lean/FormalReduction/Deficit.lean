import FormalReduction.BinaryLift

/-!
The binary deficit cannot exceed the length. An explicit integer
word at the smaller target lifts to a forbidden word otherwise.
-/

namespace Research.Modulus
open Finset

variable {N m n r j : ℕ}

theorem powers_sum_add_one (R : Type*) [CommSemiring R] (k : ℕ) :
    (∑ i ∈ range k, (2 : R)^i) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,add_right_comm,ih,pow_succ,mul_two]

/-- Every length between the initial number of distinct powers and
the all-ones length can realize the same positive integer target. -/
theorem binary_target_word (low : j ≤ n) (high : n < 2^j) :
    ∃ w : Multiset ℕ, w.card = n ∧ w.sum + 1 = 2^j ∧
        ∀ x ∈ w, ∃ i < j, 2^i = x := by
  induction n, low using Nat.le_induction with
  | base =>
    refine ⟨(range j).val.map (fun i => 2^i), ?_, ?_, ?_⟩
    · rw [Multiset.card_map]
      exact card_range _
    · exact powers_sum_add_one ℕ j
    · intro x hx
      obtain ⟨i,hi,he⟩ := Multiset.mem_map.mp hx
      exact ⟨i,mem_range.mp hi,he⟩
  | succ n _ ih =>
    obtain ⟨w, size, total, support⟩ := ih (by omega)
    have h : ∃ x ∈ w, x ≠ 1 := by
      by_contra! h
      have allOnes (v : Multiset ℕ) (ones : ∀ x ∈ v, x = 1) : v.sum = v.card := by
        induction v using Multiset.induction_on with
        | empty => simp
        | @cons x v ih =>
          have e := ones x (Multiset.mem_cons_self _ _)
          have v1 := ih (fun y hy => ones y (Multiset.mem_cons_of_mem hy))
          rw [Multiset.sum_cons, Multiset.card_cons, v1, e, Nat.add_comm]
      have := allOnes w h
      omega
    obtain ⟨x,hx,hne⟩ := h
    obtain ⟨i,hi,rfl⟩ := support x hx
    cases i with
    | zero => exact (hne rfl).elim
    | succ i =>
      obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hx
      refine ⟨2^i ::ₘ 2^i ::ₘ v,?_,?_,?_⟩
      · simp only [Multiset.card_cons] at size ⊢
        omega
      · rw [Multiset.sum_cons, pow_succ] at total
        simp only [Multiset.sum_cons]
        omega
      · intro x hx
        simp only [Multiset.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact ⟨i,by omega,rfl⟩
        · exact ⟨i,by omega,rfl⟩
        · exact support _ (Multiset.mem_cons_of_mem hx)

/-- Sum of the distinct binary labels in the cyclic group. -/
theorem binary_sum_add_one (large : 2^(n-1) ≤ N) :
    (binaryCoins n N).val.sum + 1 = (2 : ZMod N)^n := by
  have inj : Set.InjOn (fun i => (2 : ZMod N)^i) ↑(range n) := by
    apply card_image_iff.mp
    exact (binaryCoins_card_of_large large).trans (card_range _).symm
  have s : (binaryCoins n N).val.sum = ∑ x ∈ binaryCoins n N, x := by
    change _ = ((binaryCoins n N).val.map id).sum
    rw [Multiset.map_id]
  rw [s,binaryCoins,sum_image inj]
  exact powers_sum_add_one (ZMod N) n

theorem large_binary_modulus (eq : N + 2^j = 2^n) (hj : j < n) :
    2^(n-1) ≤ N := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [Nat.succ_sub_one]
  rw [pow_succ] at eq
  have smaller := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ r by omega)
  omega

/-- At modulus 2^n-2^j with j < n, validity of the binary labels
forces the sharp numerical condition 2^j ≤ n. -/
theorem valid_binary_deficit (eq : N + 2^j = 2^n) (hj : j < n)
    (hv : Valid (binaryCoins n N)) : 2^j ≤ n := by
  by_contra! high
  have large := large_binary_modulus eq hj
  have card := binaryCoins_card_of_large large
  obtain ⟨w,size,total,support⟩ := binary_target_word hj.le high
  let v : Multiset (ZMod N) := w.map (↑)
  have short : ∀ y ∈ v, y ∈ binaryCoins j N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨i,hi,rfl⟩ := support x hx
    exact mem_binaryCoins.mpr ⟨i,hi,by simp⟩
  have within : ∀ y ∈ v, y ∈ binaryCoins n N := by
    intro y hy
    obtain ⟨i,hi,e⟩ := mem_binaryCoins.mp (short y hy)
    exact mem_binaryCoins.mpr ⟨i,hi.trans hj,e⟩
  have len : v.card = (binaryCoins n N).card := by simp [v,size,card]
  have sums : v.sum = (binaryCoins n N).val.sum := by
    apply add_right_cancel (b := (1 : ZMod N))
    rw [binary_sum_add_one large, binary_wrap eq]
    simpa [v] using congrArg (fun k : ℕ => (k : ZMod N)) total
  have same := word_eq_of_valid hv within len sums
  have sub : binaryCoins n N ⊆ binaryCoins j N := by
    intro x hx
    apply short
    rw [same]
    exact hx
  have bound : (binaryCoins j N).card ≤ j :=
    le_trans card_image_le (le_of_eq (card_range _))
  have := card_le_card sub
  omega

/-- Combining the structural result with the sharp deficit bound. -/
theorem binary_lift_with_deficit [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (size : A.card = r+1)
    (eq : m + 2^j = 2^r) (hj : j < r)
    (down : AffineEquivalent (A.image (foldMap m)) (binaryCoins r m)) :
    AffineEquivalent A (binaryCoins (r+1) (2*m)) ∧
      2*m + 2^(j+1) = 2^(r+1) ∧ 2^(j+1) ≤ r+1 := by
  have lifted := binary_lift hv size eq hj down
  have next : 2*m + 2^(j+1) = 2^(r+1) := by
    rw [pow_succ, pow_succ]
    omega
  exact ⟨lifted, next, valid_binary_deficit next (Nat.succ_lt_succ hj) (lifted.valid hv)⟩

end Research.Modulus

#print axioms Research.Modulus.binary_target_word
#print axioms Research.Modulus.valid_binary_deficit
#print axioms Research.Modulus.binary_lift_with_deficit
