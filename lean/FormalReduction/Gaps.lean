import EndpointWitnesses

/-!
Successors of arbitrary injective marks in a finite abelian group.
Each mark owns the half-open arc of steps strictly after that mark
up to and including the next mark. Disjointness gives the bound
on total gaps even when several cosets are occupied.
-/

namespace Research.Modulus
open Finset

/-- The gap permutation of a finite family of marks. A single
occupied position in a coset contributes the full order of g. -/
theorem gap_permutation {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]
    (g : G) (b : I → G) (inj : Function.Injective b) :
    ∃ (f : Equiv.Perm I) (d : I → ℕ),
      (∀ i, 0 < d i) ∧ (∀ i, b (f i) = b i + d i • g) ∧
      (∑ i, d i) ≤ Fintype.card G ∧
      ∀ i j k, 0 < k → b j = b i + k • g → d i ≤ k := by
  classical
  have hits (i : I) : ∃ k : ℕ, 0 < k ∧ ∃ j, b j = b i + k • g :=
    ⟨Fintype.card G,Fintype.card_pos, i,by simp⟩
  let d (i : I) := Nat.find (hits i)
  have pos (i : I) : 0 < d i := (Nat.find_spec (hits i)).1
  have next (i : I) : ∃ j, b j = b i + d i • g := (Nat.find_spec (hits i)).2
  choose f step using next
  have least (i j : I) (k : ℕ) (hk : 0 < k) (e : b j = b i + k • g) : d i ≤ k :=
    Nat.find_min' (hits i) ⟨hk,j,e⟩
  have before (i j : I) (u v : ℕ) (hu : u ≤ d i) (hv : 0 < v)
      (e : b i + u • g = b j + v • g) : u ≤ v := by
    by_contra! h
    have jump : b j = b i + (u-v) • g := by
      apply add_right_cancel (b := v • g)
      rw [← e,add_assoc,← add_nsmul,Nat.sub_add_cancel h.le]
    have := least i j _ (by omega) jump
    omega
  have unique (i j : I) (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
      (hi : u ≤ d i) (hj : v ≤ d j) (e : b i + u • g = b j + v • g) :
      i = j ∧ u = v := by
    have eq := le_antisymm (before i j u v hi hv e) (before j i v u hj hu e.symm)
    rw [eq] at e
    exact ⟨inj (add_right_cancel e),eq⟩
  have fi : Function.Injective f := by
    intro i j h
    exact (unique i j (d i) (d j) (pos i) (pos j) le_rfl le_rfl
      (by rw [← step,← step,h])).1
  let arc (p : Σ i, Fin (d i)) := b p.1 + (p.2.val+1) • g
  have ai : Function.Injective arc := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    obtain ⟨rfl,eq⟩ := unique i j (u.val+1) (v.val+1) (by omega) (by omega) u.isLt v.isLt e
    have same : u = v := Fin.ext (Nat.succ.inj eq)
    rw [same]
  have bound := Fintype.card_le_of_injective arc ai
  simp only [Fintype.card_sigma,Fintype.card_fin] at bound
  exact ⟨Equiv.ofBijective f ⟨fi,Finite.injective_iff_surjective.mp fi⟩,d,pos,step,bound,least⟩

variable {N : ℕ} [NeZero N] {A E : Finset (ZMod N)} {g : ZMod N}

/-- The subgroup coordinate is measured after subtracting one g for
every exterior label. -/
def extMark (g : ZMod N) (S : Finset (ZMod N)) : ZMod N := S.val.sum - S.card • g

theorem exterior_mark_injective (hv : Valid A) (hg : g ∈ A)
    (hE : E ⊆ A) (avoid : g ∉ E) :
    Function.Injective (fun S : ↥E.powerset => extMark g S.val) := by
  have sub : E ⊆ A.erase g := by
    intro x hx
    exact mem_erase.mpr ⟨fun h => avoid (h ▸ hx),hE hx⟩
  intro S T e
  apply Subtype.ext
  exact Witness.anchored_sum_injective hv hg (mem_powerset.mpr ((mem_powerset.mp S.prop).trans sub))
    (mem_powerset.mpr ((mem_powerset.mp T.prop).trans sub)) e

/-- The successor permutation of exterior subsets. This applies to
any exterior sub-board avoiding the anchor g, independently of
the remaining core labels. -/
theorem exterior_gaps (hv : Valid A) (hg : g ∈ A) (hE : E ⊆ A) (avoid : g ∉ E) :
    ∃ (f : Equiv.Perm ↥E.powerset) (d : ↥E.powerset → ℕ),
      (∀ S, 0 < d S) ∧ (∀ S, extMark g (f S).val = extMark g S.val + d S • g) ∧
      (∑ S, d S) ≤ N ∧
      ∀ (S T : ↥E.powerset) (k : ℕ), 0 < k →
        extMark g T.val = extMark g S.val + k • g → d S ≤ k := by
  have gaps := gap_permutation g _ (exterior_mark_injective hv hg hE avoid)
  rwa [ZMod.card] at gaps

omit [NeZero N] in
/-- The unadjusted step includes the length gain. -/
theorem extMark_step {S T : Finset (ZMod N)} {k : ℕ}
    (step : extMark g T = extMark g S + k • g) :
    T.val.sum - S.val.sum = ((k : ℤ) + (T.card : ℤ) - (S.card : ℤ)) • g := by
  unfold extMark at step
  rw [sub_smul,add_smul,natCast_zsmul,natCast_zsmul,natCast_zsmul]
  linear_combination step

theorem permutation_gains_sum_zero {I : Type*} [Fintype I] (f : Equiv.Perm I)
    (r : I → ℕ) : ∑ i, ((r (f i) : ℤ) - (r i : ℤ)) = 0 := by
  rw [sum_sub_distrib,Equiv.sum_comp f (fun i => (r i : ℤ)),sub_self]

end Research.Modulus

#print axioms Research.Modulus.exterior_gaps
