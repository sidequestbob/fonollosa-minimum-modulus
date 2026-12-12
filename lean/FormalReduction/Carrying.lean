import FormalReduction.Deficit

/-!
A general carrying lemma and its application to binary attainment.
Only supports at a fixed modulus are used. No search or prior
minimum-modulus result is needed.
-/

namespace Research.Modulus
open Finset

variable {N n j : ℕ}

/-- Converse to word_eq_of_valid. -/
theorem valid_of_words {A : Finset (ZMod N)}
    (unique : ∀ w : Multiset (ZMod N), (∀ x ∈ w, x ∈ A) →
      w.card = A.card → w.sum = A.val.sum → w = A.val) : Valid A := by
  intro f len total x hx
  let w := A.val.bind (fun y => Multiset.replicate (f y) y)
  have inside : ∀ y ∈ w, y ∈ A := by
    intro y hy
    obtain ⟨z,hz,he⟩ := Multiset.mem_bind.mp hy
    exact (Multiset.eq_of_mem_replicate he).symm ▸ hz
  have length : w.card = A.card := by
    simp only [w,Multiset.card_bind,Function.comp_def,Multiset.card_replicate]
    exact len
  have sum : w.sum = A.val.sum := by
    have target : A.val.sum = ∑ y ∈ A, y := by
      change _ = (A.val.map id).sum
      rw [Multiset.map_id]
    rw [target]
    simp only [w,Multiset.sum_bind,Multiset.sum_replicate]
    exact total
  have eq := unique _ inside length sum
  have pos (y) (hy : y ∈ A) : 1 ≤ f y := by
    have yw : y ∈ w := eq.symm ▸ (show y ∈ A.val from hy)
    obtain ⟨z,_,he⟩ := Multiset.mem_bind.mp yw
    obtain ⟨nz,rfl⟩ := Multiset.mem_replicate.mp he
    omega
  have ones : (∑ _y ∈ A, (1:ℕ)) = ∑ y ∈ A, f y := by simpa using len.symm
  exact ((Finset.sum_eq_sum_iff_of_le pos).mp ones x hx).symm

/-- A word that is not squarefree has a pair that can be carried. -/
theorem repeated_word {α : Type*} {w : Multiset α} (h : ¬ w.Nodup) :
    ∃ (x : α) (v : Multiset α), w = x ::ₘ x ::ₘ v := by
  classical
  rw [Multiset.nodup_iff_count_le_one] at h
  push Not at h
  obtain ⟨x,hx⟩ := h
  obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < w.count x by omega))
  rw [Multiset.count_cons_self] at hx
  obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < v.count x by omega))
  exact ⟨x,u,rfl⟩

/-- Sum of least nonnegative representatives, with multiplicity. -/
def wordHeight {N : ℕ} (w : Multiset (ZMod N)) : ℕ := (w.map ZMod.val).sum

theorem wordHeight_cast [NeZero N] (w : Multiset (ZMod N)) :
    (wordHeight w : ZMod N) = w.sum := by
  rw [wordHeight, Nat.cast_multiset_sum, Multiset.map_map]
  have e : (fun k : ℕ => (k : ZMod N)) ∘ ZMod.val = id := by
    funext x
    exact ZMod.natCast_zmod_val x
  rw [e,Multiset.map_id]

theorem card_le_wordHeight {A : Finset (ZMod N)} (positive : ∀ x ∈ A, 0 < x.val)
    {w : Multiset (ZMod N)} (support : ∀ x ∈ w, x ∈ A) : w.card ≤ wordHeight w := by
  induction w using Multiset.induction_on with
  | empty => simp [wordHeight]
  | @cons x w ih =>
    have pos := positive _ (support x (Multiset.mem_cons_self _ _))
    have less := ih (fun y hy => support y (Multiset.mem_cons_of_mem hy))
    simp only [wordHeight, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons] at less ⊢
    omega

/-- The height floor survives a carry if every wrap produces a
label at least as large as the floor. A squarefree remainder with
the same residue must include the whole board. -/
theorem carry_unique [NeZero N] {A : Finset (ZMod N)} {b : ℕ}
    (positive : ∀ x ∈ A, 0 < x.val)
    (stable : ∀ x ∈ A, x+x ∈ A)
    (wrap : ∀ x ∈ A, (x+x).val = x.val+x.val ∨ b ≤ (x+x).val)
    (small : wordHeight A.val < N + b)
    {w : Multiset (ZMod N)} (support : ∀ x ∈ w, x ∈ A)
    (len : w.card ≤ A.card) (height : b ≤ wordHeight w)
    (sum : w.sum = A.val.sum) : w = A.val := by
  by_cases nd : w.Nodup
  · have sub : w ≤ A.val := (Multiset.le_iff_subset nd).mpr (fun {_} hx => support _ hx)
    let rest := A.val - w
    have e : w+rest = A.val := add_tsub_cancel_of_le sub
    have hs : rest.sum = 0 := by
      have hh := congrArg Multiset.sum e
      rw [Multiset.sum_add,sum] at hh
      exact add_left_cancel (hh.trans (add_zero _).symm)
    have ht : wordHeight w + wordHeight rest = wordHeight A.val := by
      rw [← e]
      simp [wordHeight]
    have lt : wordHeight rest < N := by omega
    have dv : N ∣ wordHeight rest :=
      (ZMod.natCast_eq_zero_iff _ _).mp ((wordHeight_cast rest).trans hs)
    have hz : wordHeight rest = 0 :=
      Nat.eq_zero_of_dvd_of_lt dv lt
    have cs := card_le_wordHeight positive (w := rest)
      (fun x hx => Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
    have zr : rest = 0 := Multiset.card_eq_zero.mp (by omega)
    rwa [zr,add_zero] at e
  · obtain ⟨x,v,rfl⟩ := repeated_word nd
    have hx : x ∈ A := support _ (Multiset.mem_cons_self _ _)
    let W := (x+x) ::ₘ v
    have within : ∀ y ∈ W, y ∈ A := by
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact stable _ hx
      · exact support _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))
    have shorter : W.card < (x ::ₘ x ::ₘ v).card := by simp [W]
    have bound : b ≤ wordHeight W := by
      simp only [W, wordHeight, Multiset.map_cons, Multiset.sum_cons] at height ⊢
      rcases wrap x hx with e | e <;> omega
    have sums : W.sum = A.val.sum := by simpa [W,add_assoc] using sum
    have eq := carry_unique positive stable wrap small within (shorter.le.trans len) bound sums
    rw [eq] at shorter
    exact (not_lt_of_ge len shorter).elim
termination_by w.card

theorem power_label_val (large : 2^(n-1) < N) {i : ℕ} (hi : i < n) :
    ((2 : ZMod N)^i).val = 2^i := by
  have cmp : 2^i < N :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ n-1)) large
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.val_natCast_of_lt cmp

theorem binary_positive (large : 2^(n-1) < N) :
    ∀ x ∈ binaryCoins n N, 0 < x.val := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_binaryCoins.mp hx
  rw [power_label_val large hi]
  positivity

theorem binary_height (large : 2^(n-1) < N) :
    wordHeight (binaryCoins n N).val + 1 = 2^n := by
  have inj : Set.InjOn (fun i => (2 : ZMod N)^i) ↑(range n) :=
    card_image_iff.mp ((binaryCoins_card_of_large large.le).trans (card_range _).symm)
  change (∑ x ∈ binaryCoins n N, x.val) + 1 = 2^n
  rw [binaryCoins, sum_image inj, ← powers_sum_add_one ℕ n]
  exact congrArg (· + 1) (sum_congr rfl fun _ hi => power_label_val large (mem_range.mp hi))

/-- The height condition in this lemma is 2^j. For the Mersenne
cycle it is one, so even a short nonempty word is impossible. -/
theorem binary_word_unique (large : 2^(n-1) < N)
    (eq : N + 2^j = 2^n) (hj : j < n)
    {w : Multiset (ZMod N)} (support : ∀ x ∈ w, x ∈ binaryCoins n N)
    (len : w.card ≤ n) (coins : 2^j ≤ w.card)
    (sum : w.sum = (binaryCoins n N).val.sum) : w = (binaryCoins n N).val := by
  have : NeZero N := ⟨(Nat.zero_le _ |>.trans_lt large).ne'⟩
  have pos := binary_positive large
  apply carry_unique (b := 2^j) pos _ _ _ support _ (coins.trans (card_le_wordHeight pos support)) sum
  · intro x hx
    simpa using binary_closed eq hj x hx
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_binaryCoins.mp hx
    rw [← two_mul, ← pow_succ']
    by_cases h : i+1 = n
    · exact Or.inr (by rw [h,binary_wrap eq,power_label_val large hj])
    · exact Or.inl (by rw [power_label_val large (by omega : i+1 < n),
        power_label_val large hi, pow_succ, mul_two])
  · have := binary_height large
    omega
  · rwa [binaryCoins_card_of_large large.le]

theorem two_pow_strict_above (hn : 3 ≤ n) : n < 2^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n le ih =>
    rw [Nat.succ_sub_one]
    rw [show 2^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]]
    omega

theorem binary_strict_large (hn : 3 ≤ n) (eq : N + 2^j = 2^n) (small : 2^j ≤ n) :
    2^(n-1) < N := by
  have := two_pow_strict_above hn
  rw [show 2^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]] at eq
  omega

theorem valid_pair {x y : ZMod N} (h : x ≠ y) : Valid ({x,y} : Finset (ZMod N)) := by
  intro f len total z hz
  simp [h] at len total
  have fx : f x = 1 := by
    by_contra hn
    have d : (f x = 0 ∧ f y = 2) ∨ (f x = 2 ∧ f y = 0) := by omega
    rcases d with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> simp [hx,hy] at total <;> grind
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> omega

/-- Attainment throughout the entire claimed spectrum. -/
theorem valid_binary_of_deficit (hn : 2 ≤ n) (eq : N + 2^j = 2^n)
    (small : 2^j ≤ n) : Valid (binaryCoins n N) := by
  have hj : j < n := by
    have : j < 2^j := Nat.lt_two_pow_self
    omega
  by_cases two : n = 2
  · subst n
    have large := large_binary_modulus eq hj
    have two := binaryCoins_card_of_large large
    obtain ⟨x,y,hxy,e⟩ := Finset.card_eq_two.mp two
    rw [e]
    exact valid_pair hxy
  have large := binary_strict_large (by omega) eq small
  apply valid_of_words
  intro w support len sum
  rw [binaryCoins_card_of_large large.le] at len
  exact binary_word_unique large eq hj support len.le (by omega) sum

/-- In particular, the unrestricted minimum is at most threshold n. -/
theorem threshold_attained (n : ℕ) (hn : 2 ≤ n) :
    0 < threshold n ∧ ∃ A : Finset (ZMod (threshold n)), A.card = n ∧ Valid A := by
  have small : 2^(Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have short : 2^(Nat.log 2 n) < 2^n := small.trans_lt Nat.lt_two_pow_self
  have eq : threshold n + 2^(Nat.log 2 n) = 2^n := Nat.sub_add_cancel short.le
  have hj : Nat.log 2 n < n := by
    have : Nat.log 2 n < 2^(Nat.log 2 n) := Nat.lt_two_pow_self
    omega
  exact ⟨by omega, binaryCoins n (threshold n),
    binaryCoins_card_of_large (large_binary_modulus eq hj), valid_binary_of_deficit hn eq small⟩
end Research.Modulus

#print axioms Research.Modulus.valid_of_words
#print axioms Research.Modulus.carry_unique
#print axioms Research.Modulus.valid_binary_of_deficit
#print axioms Research.Modulus.threshold_attained
