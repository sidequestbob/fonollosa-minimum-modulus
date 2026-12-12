import FormalReduction.Order
import FormalReduction.Reduction

/-!
Recognition of the two stable branches in the original cyclic
group. The generator and the involution are normalized by the
same unit.
-/

namespace Research.Modulus
open Finset

variable {N m : ℕ}

theorem gcd_of_order [NeZero N] {g : ZMod N} {d : ℕ}
    (eq : N = d * addOrderOf g) : N.gcd g.val = d := by
  have product := Nat.div_mul_cancel (Nat.gcd_dvd_left N g.val)
  rw [← ZMod.addOrderOf_coe _ (NeZero.ne N),ZMod.natCast_zmod_val] at product
  have pos : 0 < addOrderOf g := by
    have := NeZero.pos N
    by_contra! h
    rw [show addOrderOf g = 0 by omega,mul_zero] at eq
    omega
  exact Nat.mul_left_cancel pos (product.trans (eq.trans (Nat.mul_comm ..)))

theorem unit_of_order [NeZero N] {g : ZMod N} (eq : addOrderOf g = N) :
    IsUnit g := by
  have gcd := gcd_of_order (g := g) (d := 1) (by rw [one_mul,eq])
  have unit := (ZMod.isUnit_iff_coprime g.val N).mpr
    (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm,gcd]))
  rwa [ZMod.natCast_zmod_val] at unit

theorem twice_unit_of_order [NeZero m] {g : ZMod (2*m)}
    (eq : addOrderOf g = m) : ∃ u : ZMod (2*m), IsUnit u ∧ 2*u = g := by
  have gcd := gcd_of_order (g := g) (d := 2) (by rw [eq])
  have div := Nat.gcd_dvd_right (2*m) g.val
  rw [gcd] at div
  obtain ⟨k,hk⟩ := div
  rw [hk,Nat.gcd_mul_left] at gcd
  have cop : m.gcd k = 1 := Nat.mul_left_cancel (by decide : 0 < 2)
    (gcd.trans (by simp))
  have small : IsUnit (k : ZMod m) :=
    (ZMod.isUnit_iff_coprime k m).mpr (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm,cop]))
  obtain ⟨u,hu,proj⟩ := exists_unit_lift (dvd_mul_left m 2) small
  have same : foldMap m u = foldMap m (k : ZMod (2*m)) := by rw [map_natCast]; exact proj
  refine ⟨u,hu,?_⟩
  rw [two_mul u,(foldMap_eq_iff ..).mp same,← Nat.cast_add,← two_mul k,← hk,ZMod.natCast_zmod_val]

theorem unit_fixes_half [NeZero m] {u : ZMod (2*m)} (unit : IsUnit u) :
    u * (m : ZMod (2*m)) = m := by
  apply (foldMap_kernel _ (by rw [map_mul,map_natCast,ZMod.natCast_self,mul_zero])).resolve_left
  intro zero
  exact half_ne_zero (unit.mul_right_injective (zero.trans (mul_zero _).symm))

namespace Orbit

variable [NeZero N] {A C : Finset (ZMod N)} {g t : ZMod N}

theorem order_divides (g : ZMod N) : addOrderOf g ∣ N := by
  have h := addOrderOf_dvd_card (x := g)
  rwa [ZMod.card] at h

theorem Stable.binary (h : Stable A A) (inj : DoubleInj A)
    (hg : g ∈ A) (short : N < 2^A.card) :
    N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N) := by
  have ord := h.order inj hg
  have hn := NeZero.pos N
  have eq := Nat.eq_of_dvd_of_lt_two_mul (NeZero.ne N) (order_divides g) (by omega)
  have size := card_pos.mpr (show A.Nonempty from ⟨g,hg⟩)
  have large := large_binary_modulus (N := N) (j := 0) (n := A.card) (by rw [pow_zero]; omega) size
  exact ⟨by omega,(affine_binary_of_unit_closed large rfl
    ⟨g,hg,unit_of_order eq.symm⟩ (fun _ hx => h.closed hx)).symm⟩

theorem modulus_with_involution {p : ℕ} (size : 2 ≤ p) (ord : addOrderOf g + 1 = 2^p)
    (nz : t ≠ 0) (order : t+t = 0) (short : N < 2^(p+1)) :
    ∃ m : ℕ, addOrderOf g = m ∧ N = 2*m := by
  have half := double_collision (x := t) (y := 0) (by simpa) nz
  rw [sub_zero] at half
  have dp : 2 ∣ N := ⟨t.val,half.symm⟩
  have odd : Odd (addOrderOf g) := by
    have eq : 2^p = 2^(p-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
    exact ⟨2^(p-1)-1,by omega⟩
  have dvd := (Nat.coprime_two_left.mpr odd).mul_dvd_of_dvd_of_dvd dp (order_divides g)
  have floor := Nat.pow_le_pow_right (by decide : 0 < 2) size
  rw [pow_succ] at short
  exact ⟨addOrderOf g,rfl,Nat.eq_of_dvd_of_lt_two_mul (NeZero.ne N) dvd (by omega)⟩

theorem Stable.even_normalization [NeZero m]
    {A C : Finset (ZMod (2*m))} {g : ZMod (2*m)}
    (h : Stable A C) (inj : DoubleInj A) (hg : g ∈ C) (ord : addOrderOf g = m)
    (full : A = insert (m : ZMod (2*m)) C) :
    AffineEquivalent A (insert (m : ZMod (2*m)) (evenCycle C.card (2*m))) := by
  obtain ⟨u,unit,mult⟩ := twice_unit_of_order ord
  have e : (evenCycle C.card (2*m)).image (fun x => u*x+0) = C := by
    have orbit := (h.orbit inj hg).2
    rw [evenCycle,binaryCoins,image_image,image_image]
    apply Eq.trans _ orbit
    congr 1
    funext k
    simp only [Function.comp_apply,iterate,← mult]
    ring
  apply AffineEquivalent.symm
  refine ⟨u,0,unit,?_⟩
  rw [image_insert,e,add_zero,unit_fixes_half unit]
  exact full.symm

theorem Stable.even (h : Stable A C) (large : 2 ≤ C.card)
    (inj : DoubleInj A) (hg : g ∈ C) (short : N < 2^A.card)
    (out : t ∉ C) (nz : t ≠ 0) (order : t+t = 0) (eq : A = insert t C)
    (odd : Odd C.card) : EvenException A := by
  have size : A.card = C.card+1 := by rw [eq,card_insert_of_notMem out]
  rw [size] at short
  have ord := h.order inj hg
  obtain ⟨m,hm,mod⟩ := modulus_with_involution large ord nz order short
  subst N
  have : NeZero m := ⟨by have := NeZero.pos (2*m); omega⟩
  have half : t = (m : ZMod (2*m)) :=
    (foldMap_kernel _ ((foldMap_eq_zero_iff _).mpr order)).resolve_left nz
  have normal := h.even_normalization inj hg hm (by rw [← half]; exact eq)
  have parity : Even (C.card+1) := by
    obtain ⟨k,hk⟩ := odd
    exact ⟨k+1,by omega⟩
  unfold EvenException
  rw [size,Nat.add_sub_cancel]
  exact ⟨parity,m,rfl,by omega,normal⟩

end Orbit
end Research.Modulus
