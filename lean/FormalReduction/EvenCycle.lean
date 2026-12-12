import FormalReduction.Deficit
import FormalReduction.Terminal

/-!
The exceptional cycle with the involution admits no antipodal lift.
The proof applies to all cycle lengths at least three, with no parity
restriction on the length of the full board.
-/

namespace Research.Modulus
open Finset

variable {N h r : ℕ}

/-- The cyclic part of cycleWithInvolution, written at a generic modulus. -/
def evenCycle (r N : ℕ) : Finset (ZMod N) :=
  (binaryCoins r N).image (fun x => 2*x)

theorem mem_evenCycle {x : ZMod N} :
    x ∈ evenCycle r N ↔ ∃ i < r, (2 : ZMod N)^(i+1) = x := by
  simp [evenCycle,binaryCoins,mem_image,pow_succ']

theorem evenCycle_card (large : 2^r ≤ N) : (evenCycle r N).card = r := by
  have large' : 2^((r+1)-1) ≤ N := by simpa
  have inj : Set.InjOn (fun i => (2 : ZMod N)^i) ↑(range (r+1)) :=
    card_image_iff.mp ((binaryCoins_card_of_large large').trans (card_range _).symm)
  have e : evenCycle r N = (range r).image (fun i => (2 : ZMod N)^(i+1)) := by
    ext x
    simp [mem_evenCycle,mem_image]
  rw [e, card_image_of_injOn,card_range]
  intro i hi j hj he
  exact Nat.succ.inj (inj (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi)))
                            (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hj))) he)

theorem evenCycle_stable (eq : N + 2 = 2^(r+1)) (hr : 0 < r) :
    (evenCycle r N).image (fun x => x+x) = evenCycle r N := by
  have wrap : (2 : ZMod N)^(r+1) = 2 := by
    simpa using binary_wrap (m := N) (j := 1) (r := r+1) (by simpa)
  symm
  apply eq_of_subset_of_card_le _ card_image_le
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_evenCycle.mp hx
  cases i with
  | zero =>
    have last : (2 : ZMod N)^r ∈ evenCycle r N :=
      mem_evenCycle.mpr ⟨r-1,by omega,by rw [Nat.sub_add_cancel hr]⟩
    exact mem_image.mpr ⟨_,last,by rw [← two_mul, ← pow_succ',wrap,pow_one]⟩
  | succ i =>
    have prev : (2 : ZMod N)^(i+1) ∈ evenCycle r N :=
      mem_evenCycle.mpr ⟨i,by omega,rfl⟩
    exact mem_image.mpr ⟨_,prev,by rw [← two_mul, ← pow_succ']⟩

theorem involution_outside_stable {C : Finset (ZMod N)}
    (cycle : C.image (fun x => x+x) = C)
    {t : ZMod N} (order : t+t = 0) (hn : t ≠ 0) : t ∉ C := by
  intro ht
  have z : (0 : ZMod N) ∈ C := by
    rw [← cycle]
    exact mem_image.mpr ⟨t,ht,order⟩
  have inj : Set.InjOn (fun x : ZMod N => x+x) ↑C := card_image_iff.mp (by rw [cycle])
  exact hn (inj ht z (by simpa))

/-- The downstairs cycle at modulus 2h, h+1 = 2^r, with the
involution inserted, is terminal even after an affine change. -/
theorem even_exception_terminal [NeZero h]
    {A : Finset (ZMod (2*(2*h)))} (hv : Valid A) (hn : ¬ DoubleInj A)
    (eq : h+1 = 2^r) (hr : 3 ≤ r)
    (down : AffineEquivalent (A.image (foldMap (2*h)))
      (insert (h : ZMod (2*h)) (evenCycle r (2*h)))) : False := by
  have mod : 2*h + 2 = 2^(r+1) := by rw [pow_succ]; omega
  have large : 2^r ≤ 2*h := by have := NeZero.pos h; omega
  have stable := evenCycle_stable mod (by omega)
  have out := involution_outside_stable stable (half_add_half h) half_ne_zero
  obtain ⟨A',ae,proj⟩ := lift_affine_equivalence (dvd_mul_left (2*h) 2) down
  exact cycle_involution_terminal (ae.valid hv) (fun hd => hn (ae.symm.doubleInj hd))
    half_ne_zero (half_add_half h) out (by rw [evenCycle_card large]; exact hr) stable proj

theorem cycleWithInvolution_terminal {n : ℕ} (hn : 4 ≤ n)
    {A : Finset (ZMod (2*(2*(2^(n-1)-1))))} (hv : Valid A) (nd : ¬ DoubleInj A)
    (down : AffineEquivalent (A.image (foldMap (2*(2^(n-1)-1))))
      (cycleWithInvolution n)) : False := by
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ n-1 by omega)
  have : NeZero (2^(n-1)-1) := ⟨by omega⟩
  exact even_exception_terminal hv nd (r := n-1) (by omega) (by omega) down

end Research.Modulus

#print axioms Research.Modulus.even_exception_terminal
#print axioms Research.Modulus.cycleWithInvolution_terminal
