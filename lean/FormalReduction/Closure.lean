import FormalReduction.CycleFees
import FormalReduction.Extension

/-!
A doubling-stable part of size at least four forces closure
outside the single possible involution. This is a consequence of
the bound 16 |K| ≤ 15 N for kept masks when a double is missing.
-/

namespace Research.Modulus
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)}
    {b : ZMod N} {D : Finset (Cube A)} {f : Cube A → Cube A}

namespace Orbit

theorem Returns.gain_total (t : Returns A C b D f) :
    (∑ S ∈ D, gain f S) + D.card ≤
      2 * ((level f D 1).card : ℤ) + (level f D 0).card := by
  have item (S) (hs : S ∈ D) : gain f S + 1 ≤
      (if gain f S = 1 then 2 else 0) + (if gain f S = 0 then 1 else 0) := by
    have := t.gain_le hs
    split_ifs <;> omega
  have bound := sum_le_sum item
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at bound
  unfold level
  rw [mul_comm (2 : ℤ)]
  exact bound

theorem Returns.density [NeZero N] (t : Returns A C b D f) (inj : DoubleInj A) :
    16 * (kept A C).card ≤ 15 * N := by
  have holes := t.holes
  have partition := card_sdiff_add_card_eq_card t.before
  have one := t.level_one inj
  have zero := t.level_zero inj
  have drift := t.drift
  have total := t.gain_total
  omega

theorem Stable.closure [NeZero N] (h : Stable A C) (large : 4 ≤ C.card)
    (short : N < 2^A.card) (inj : DoubleInj A) :
    ∀ x ∈ A, x+x ∈ A ∨ x+x = 0 := by
  intro x hx
  by_contra! no
  obtain ⟨D,f,t⟩ := h.returns hx no.1 no.2
  have le := t.density inj
  have ge := kept_count h.sub large
  omega

end Orbit

theorem four_path_closure [NeZero N] {g : ZMod N}
    (short : N < 2^A.card) (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    ∀ x ∈ A, x+x ∈ A ∨ x+x = 0 := by
  obtain ⟨C,sub,size,cycle⟩ := four_path_cycle short hv inj path nd
  exact Orbit.Stable.closure ⟨hv,sub,cycle⟩ size short inj

end Research.Modulus

#print axioms Research.Modulus.Orbit.Returns.density
#print axioms Research.Modulus.four_path_closure
