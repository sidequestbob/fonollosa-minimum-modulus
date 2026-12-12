import FormalReduction.Carrying
import FormalReduction.EvenCycle

/-!
The binary cycle plus its nonzero involution is valid exactly at
even length. This proves the existing CycleWithInvolutionParity target.
-/

namespace Research.Modulus
open Finset

variable {N r h : ℕ}

theorem split_insert_word {A : Finset (ZMod N)} {t : ZMod N}
    (w : Multiset (ZMod N)) (support : ∀ x ∈ w, x ∈ insert t A) :
    ∃ (k : ℕ) (v : Multiset (ZMod N)), (∀ x ∈ v, x ∈ A) ∧
        w = Multiset.replicate k t + v := by
  induction w using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp,by simp⟩
  | @cons x w ih =>
    obtain ⟨k,v,inside,rfl⟩ := ih (fun y hy => support y (Multiset.mem_cons_of_mem hy))
    have hx := support x (Multiset.mem_cons_self _ _)
    rcases mem_insert.mp hx with e | e
    · subst x
      exact ⟨k+1,v,inside,by rw [Multiset.replicate_succ,Multiset.cons_add]⟩
    · refine ⟨k,x ::ₘ v,?_,by rw [Multiset.add_cons]⟩
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact e
      · exact inside y hy

theorem odd_smul_involution {t : ZMod N} (order : t+t = 0)
    {k : ℕ} (odd : Odd k) : k • t = t := by
  obtain ⟨i,rfl⟩ := odd
  rw [add_nsmul,one_nsmul,mul_nsmul,two_nsmul,order,smul_zero,zero_add]

theorem evenCycle_height (large : 2^r < N) :
    wordHeight (evenCycle r N).val + 2 = 2^(r+1) := by
  have large' : 2^((r+1)-1) < N := by simpa
  have e : evenCycle r N = (range r).image (fun i => (2 : ZMod N)^(i+1)) := by
    ext x
    simp [mem_evenCycle,mem_image]
  have inj : Set.InjOn (fun i => (2 : ZMod N)^(i+1)) ↑(range r) := by
    apply card_image_iff.mp
    rw [← e,evenCycle_card large.le,card_range]
  change (∑ x ∈ evenCycle r N, x.val) + 2 = 2^(r+1)
  rw [e, sum_image inj]
  have same : (∑ i ∈ range r, ((2 : ZMod N)^(i+1)).val) = (∑ i ∈ range r, 2^i) * 2 := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [power_label_val large' (Nat.succ_lt_succ (mem_range.mp hi)),pow_succ]
  rw [same,pow_succ,← powers_sum_add_one ℕ r,add_mul,one_mul]

/-- A stable set whose natural representatives sum to the modulus
admits no shorter nonempty zero-sum word. -/
theorem stable_cycle_shortest [NeZero N] {C : Finset (ZMod N)}
    (positive : ∀ x ∈ C, 0 < x.val)
    (cycle : C.image (fun x => x+x) = C)
    (height : wordHeight C.val = N)
    {w : Multiset (ZMod N)} (support : ∀ x ∈ w, x ∈ C)
    (nonempty : 1 ≤ w.card) (short : w.card ≤ C.card)
    (sum : w.sum = 0) : w = C.val := by
  have closed (x) (hx : x ∈ C) : x+x ∈ C := cycle ▸ mem_image_of_mem (fun z => z+z) hx
  have zero : C.val.sum = 0 := by rw [← wordHeight_cast,height,ZMod.natCast_self]
  exact carry_unique positive closed (fun x hx => Or.inr (positive _ (closed x hx)))
    (by omega : wordHeight C.val < N+1) support short
    (nonempty.trans (card_le_wordHeight positive support)) (sum.trans zero.symm)

/-- Generic parity criterion. A map to Z/2 separates the cycle from
the involution. -/
theorem valid_insert_involution_iff [NeZero N] {C : Finset (ZMod N)}
    (size : 1 ≤ C.card)
    (positive : ∀ x ∈ C, 0 < x.val)
    (cycle : C.image (fun x => x+x) = C)
    (height : wordHeight C.val = N)
    {t : ZMod N} (order : t+t = 0) (hn : t ≠ 0)
    (π : ZMod N →+ ZMod 2) (parity : π t = 1)
    (even : ∀ x ∈ C, π x = 0) :
    Valid (insert t C) ↔ Even (C.card+1) := by
  have out := involution_outside_stable cycle order hn
  have zero : C.val.sum = 0 := by rw [← wordHeight_cast,height,ZMod.natCast_self]
  have one : (insert t C).val.sum = t := by rw [Finset.insert_val_of_notMem out,Multiset.sum_cons,zero,add_zero]
  have size' : (insert t C).card = C.card+1 := card_insert_of_notMem out
  constructor
  · intro hv
    by_contra he
    have odd : Odd (C.card+1) := Nat.not_even_iff_odd.mp he
    let w := Multiset.replicate (C.card+1) t
    have support : ∀ x ∈ w, x ∈ insert t C := by
      intro x hx
      rw [Multiset.eq_of_mem_replicate hx]
      exact mem_insert_self _ _
    have same := word_eq_of_valid hv support (by simp [w,size']) (by
      rw [one,Multiset.sum_replicate,odd_smul_involution order odd])
    have nd : w.Nodup := same ▸ (insert t C).nodup
    have count := Multiset.nodup_iff_count_le_one.mp nd t
    have cardinal : C.card+1 ≤ 1 := by simpa [w] using count
    omega
  · intro he
    apply valid_of_words
    intro w support len sum
    obtain ⟨k,v,inside,rfl⟩ := split_insert_word w support
    rw [Multiset.card_add,Multiset.card_replicate,size'] at len
    rw [Multiset.sum_add,Multiset.sum_replicate,one] at sum
    have vz : π v.sum = 0 := by
      clear len sum support
      induction v using Multiset.induction_on with
      | empty => simp
      | @cons x v ih =>
        rw [Multiset.sum_cons,map_add,even _ (inside _ (Multiset.mem_cons_self _ _)),
          ih (fun _ hx => inside _ (Multiset.mem_cons_of_mem hx)),zero_add]
    have p := congrArg π sum
    rw [map_add,map_nsmul,vz,parity,add_zero,nsmul_eq_mul,mul_one] at p
    have odd : Odd k := ZMod.natCast_eq_one_iff_odd.mp p
    rw [odd_smul_involution order odd] at sum
    have nz : 1 ≤ v.card := by
      obtain ⟨i,hi⟩ := odd
      obtain ⟨j,hj⟩ := he
      omega
    have bound : v.card ≤ C.card := by
      obtain ⟨i,hi⟩ := odd
      omega
    have total : v.sum = 0 := add_left_cancel (sum.trans (add_zero _).symm)
    have eq := stable_cycle_shortest positive cycle height inside nz bound total
    have card : v.card = C.card := congrArg Multiset.card eq
    rw [show k = 1 by omega,eq,Finset.insert_val_of_notMem out]
    simp

theorem even_exception_valid_iff [NeZero h]
    (eq : h+1 = 2^r) (hr : 3 ≤ r) :
    Valid (insert (h : ZMod (2*h)) (evenCycle r (2*h))) ↔ Even (r+1) := by
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have large : 2^r < 2*h := by omega
  have mod : 2*h + 2 = 2^(r+1) := by rw [pow_succ]; omega
  have size := evenCycle_card large.le
  have pos : ∀ x ∈ evenCycle r (2*h), 0 < x.val := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_evenCycle.mp hx
    rw [power_label_val (by simpa : 2^((r+1)-1) < 2*h) (Nat.succ_lt_succ hi)]
    positivity
  have stable := evenCycle_stable mod (by omega)
  have height : wordHeight (evenCycle r (2*h)).val = 2*h := by
    have := evenCycle_height large
    omega
  let π := ZMod.castHom (dvd_mul_right 2 h) (ZMod 2)
  have parity : π (h : ZMod (2*h)) = 1 := by
    rw [map_natCast,ZMod.natCast_eq_one_iff_odd]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    rw [pow_succ] at eq
    exact ⟨2^k-1,by omega⟩
  have even : ∀ x ∈ evenCycle r (2*h), π x = 0 := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    rw [map_mul,map_ofNat,show (2 : ZMod 2) = 0 by decide,zero_mul]
  have criterion := valid_insert_involution_iff (by omega : 1 ≤ (evenCycle r (2*h)).card)
    pos stable height (half_add_half h) half_ne_zero π.toAddMonoidHom parity even
  rwa [size] at criterion

theorem cycleWithInvolutionParity_proved : CycleWithInvolutionParity := by
  intro n hn
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ n-1 by omega)
  have : NeZero (2^(n-1)-1) := ⟨by omega⟩
  have eq := even_exception_valid_iff (h := 2^(n-1)-1) (r := n-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at eq
  exact eq

end Research.Modulus

#print axioms Research.Modulus.valid_insert_involution_iff
#print axioms Research.Modulus.cycleWithInvolutionParity_proved
