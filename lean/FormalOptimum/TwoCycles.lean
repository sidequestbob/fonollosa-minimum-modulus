import FormalOptimum.Intersections
import FormalOptimum.Orders

/-! Two stable cycles must coincide or have coprime lengths, in every positive cyclic order. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

open Orbit Deletion
variable {C D S T : Finset (ZMod M)} {g x y z : ZMod M}


/-- A nontrivial stable cycle is recorded in coordinates relative to
its center c. Its labels in A are x+c for x ∈ C. -/
structure Centered (A : Finset (ZMod M)) (c : ZMod M) (C : Finset (ZMod M)) : Prop where
  valid : Valid A
  large : 2 ≤ C.card
  inside : ∀ a ∈ C, a+c ∈ A
  cycle : C.image (fun z => z+z) = C

def moved (c : ZMod M) (A : Finset (ZMod M)) := A.image (fun z => z-c)

lemma moved_aff (u : ZMod M) (A : Finset (ZMod M)) : AffineEquivalent A (moved u A) :=
  ⟨1,-u,isUnit_one,by simp [moved,sub_eq_add_neg]⟩

lemma Centered.stable (h : Centered A u C) : Stable (moved u A) C := by
  refine ⟨(moved_aff _ _).valid h.valid,?_,h.cycle⟩
  intro x hx
  exact mem_image.mpr ⟨x+u,h.inside x hx,add_sub_cancel_right _ _⟩

lemma Centered.some_label (h : Centered A u C) : C.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h.large)

lemma cycle_size_gcd [NeZero M] (h : Stable A C) (hg : g ∈ C) (p : Stable D D)
    (hy : y ∈ D) :
    (addOrderOf g).gcd (addOrderOf y) = 2^(C.card.gcd D.card)-1 := by
  have one : addOrderOf g = 2^C.card-1 := by rw [← core_order h hg,Nat.add_sub_cancel]
  have two : addOrderOf y = 2^D.card-1 := by rw [← core_order p hy,Nat.add_sub_cancel]
  rw [one,two,Nat.pow_sub_one_gcd_pow_sub_one]

theorem same_or_coprime [NeZero M] (h : Centered A u C) (p : Centered A v D) :
    (u = v ∧ C = D) ∨ Nat.Coprime C.card D.card := by
  by_cases cop : Nat.Coprime C.card D.card
  · exact Or.inr cop
  obtain ⟨g,hg⟩ := h.some_label
  obtain ⟨y,hy⟩ := p.some_label
  have pos := Nat.gcd_pos_of_pos_left D.card (card_pos.mpr h.some_label)
  have ne := mt Nat.coprime_iff_gcd_eq_one.mpr cop
  have low := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ C.card.gcd D.card by omega)
  have high : 1 < (addOrderOf g).gcd (addOrderOf y) := by
    rw [cycle_size_gcd h.stable hg (core_ok p.stable) hy]
    omega
  obtain ⟨z,nz,hc,hd⟩ := common_element high (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have within (a) (ha : a ∈ D) : a+(v-u) ∈ moved u A :=
    mem_image.mpr ⟨a+v,p.inside a ha,by abel⟩
  obtain ⟨zero,eq⟩ := cycles_meet h.stable hg (core_ok p.stable) hy p.large within nz hc hd
  exact Or.inl ⟨(sub_eq_zero.mp zero).symm,eq.symm⟩

/-- At every modulus there is at most one nontrivial cycle of any
given length, including its center. -/
theorem equal_size [NeZero M] (h : Centered A u C) (p : Centered A v D)
    (eq : C.card = D.card) : u = v ∧ C = D := by
  apply (same_or_coprime h p).resolve_right
  intro cop
  have one := cop.gcd_eq_one
  rw [eq,Nat.gcd_self] at one
  have := p.large
  omega

end
#print axioms same_or_coprime
#print axioms equal_size
end FormalOptimum
