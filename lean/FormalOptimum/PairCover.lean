import FormalOptimum.PairTypes

/-! Every pair extends exactly when the odd part is one or a Mersenne prime. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}


variable {r d : ℕ}

lemma allowed_of_prime (x y : ZMod M) (hr : 0 < r) (form : M = 2^j*(2^r-1))
    (h : 2^r-1 = 1 ∨ Nat.Prime (2^r-1)) : allowed j r x y := by
  have dv : divisor (x-y) ∣ 2^j*(2^r-1) := form ▸ Nat.gcd_dvd_left _ _
  obtain ⟨a,b,aa,bb,e⟩ := Nat.dvd_mul.mp dv
  obtain ⟨t,tj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp aa
  have hb : b = 1 ∨ b = 2^r-1 := by
    rcases h with one | prime
    · rw [one] at bb
      exact Or.inl (Nat.eq_one_of_dvd_one bb)
    · exact (Nat.dvd_prime prime).mp bb
  rcases hb with rfl | rfl
  · exact ⟨t,1,tj,one_dvd _,by decide,e.symm⟩
  · exact ⟨t,r,tj,dvd_refl r,hr,e.symm⟩

lemma mersenne_mod (hr : 2 ≤ r) : (2^r-1)%4 = 3 := by
  have e : 2^r = 4*2^(r-2) := by
    rw [show 4 = 2^2 by decide,← pow_add,Nat.add_sub_of_le hr]
  have low := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  omega

lemma odd_divisor_test [NeZero M] (hr : 0 < r) (form : M = 2^j*(2^r-1))
    (dv : d ∣ 2^r-1) (lo : 2 ≤ d) (lt : d < 2^r-1)
    (all : ∀ x y : ZMod M, x ≠ y → allowed j r x y) : d%4 = 3 := by
  have dm : d ∣ M := dv.trans (form.symm ▸ dvd_mul_left _ _)
  have size := Nat.le_of_dvd (NeZero.pos M) (show 2^r-1 ∣ M by rw [form]; exact dvd_mul_left ..)
  have nz : (d : ZMod M) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  obtain ⟨t,s,_,_,sp,value⟩ := all _ _ nz
  rw [sub_zero,divisor_cast,Nat.gcd_eq_right dm] at value
  have odd : Nat.Coprime 2 d := by
    apply Nat.Coprime.of_dvd_right dv
    simpa using mersenne_coprime hr 1
  have zero : t = 0 := by
    by_contra ht
    have dd : 2 ∣ d := by
      rw [value]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ ht) _
    exact absurd (odd.eq_one_of_dvd dd) (by decide)
  rw [zero,pow_zero,one_mul] at value
  have ss : 2 ≤ s := by
    by_contra! less
    rw [show s = 1 by omega] at value
    omega
  rw [value,mersenne_mod ss]

lemma allowed_iff_prime [NeZero M] (hr : 0 < r) (form : M = 2^j*(2^r-1)) :
    (∀ x y : ZMod M, x ≠ y → allowed j r x y) ↔
      2^r-1 = 1 ∨ Nat.Prime (2^r-1) := by
  constructor
  · intro all
    by_cases rr : r = 1
    · left; rw [rr]; decide
    right
    have high : 2 ≤ r := by omega
    have low := Nat.pow_le_pow_right (by decide : 0 < 2) high
    by_contra np
    obtain ⟨a,dv,ha,sa⟩ := Nat.exists_dvd_of_not_prime2 (by omega) np
    have first := odd_divisor_test hr form dv ha sa all
    obtain ⟨b,eq⟩ := dv
    have hb : 2 ≤ b := by
      by_contra! small
      interval_cases b <;> simp at eq <;> omega
    have sb : b < 2^r-1 := by nlinarith
    have second := odd_divisor_test hr form (show b ∣ 2^r-1 by rw [eq]; exact dvd_mul_left ..)
      hb sb all
    have mod := mersenne_mod high
    rw [eq,Nat.mul_mod,first,second] at mod
    contradiction
  · exact fun h x y _ => allowed_of_prime x y hr form h

theorem pair_cover (hn : 2 ≤ n) (pos : 0 < M) (eq : M+2^j = 2^n)
    (small : 2^j ≤ n) (scope : 6 ≤ n ∨ M = threshold n) :
    (∀ x y : ZMod M, x ≠ y →
      ∃ A : Finset (ZMod M), A.card = n ∧ Valid A ∧ x ∈ A ∧ y ∈ A) ↔
      2^(n-j)-1 = 1 ∨ Nat.Prime (2^(n-j)-1) := by
  let _ : NeZero M := ⟨pos.ne'⟩
  have hj := deficit_lt small
  rw [← allowed_iff_prime (by omega) (pair_modulus eq hj)]
  exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun ne =>
    pair_criterion hn pos eq small scope ne

end
#print axioms pair_cover
end FormalOptimum
