import FormalDomains.Mixed

/-!
Repeated masks may have the same reduced signs. We keep the
distinct original rows, and count masks in a fiber by their choices
away from the prescribed positions. At each prescribed position it
suffices that one of the masks has fixed membership.
-/

namespace FormalDomains
open Finset Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {ι : Type*} {A B : Finset (ZMod M)} {X : Finset ι} {z : ZMod M}

def density (A : Finset (ZMod M)) (X : Finset ι) : ℚ := X.card / (2:ℚ)^A.card

abbrev Rule (M : ℕ) := Finset (ZMod M) × Finset (ZMod M)

def pos (B : Finset (ZMod M)) (r : Rule M) := r.1 \ B
def neg (B : Finset (ZMod M)) (r : Rule M) := r.2 \ B

structure Masks (A : Finset (ZMod M)) (X : Finset ι) (z : ZMod M) where
  left : ι → Finset (ZMod M)
  right : ι → Finset (ZMod M)
  first : ∀ i ∈ X, left i ⊆ A
  second : ∀ i ∈ X, right i ⊆ A
  length : ∀ i ∈ X, (left i).card = (right i).card
  sum : ∀ i ∈ X, disp (left i) (right i) = z
  unique : Set.InjOn left ↑X

namespace Masks

def signs (h : Masks A X z) (i : ι) : Rule M :=
  (h.left i \ h.right i,h.right i \ h.left i)

def rows (h : Masks A X z) := X.image h.signs

def Frozen (h : Masks A X z) (B : Finset (ZMod M)) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, ∀ x ∈ B,
    (x ∈ h.left i ↔ x ∈ h.left j) ∨ (x ∈ h.right i ↔ x ∈ h.right j)

theorem signs_mem (h : Masks A X z) {i : ι} (hi : i ∈ X) :
    h.signs i ∈ h.rows := mem_image_of_mem _ hi

theorem fixed (h : Masks A X z) : Fixed A h.rows Prod.fst Prod.snd z := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact sdiff_subset.trans (h.first i hi)
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact sdiff_subset.trans (h.second i hi)
  · intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).1
  · exact fun _ _ _ _ e f => Prod.ext e f
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    apply Eq.trans _ (h.sum i hi)
    simp only [signs,disp,val_sum_id]
    exact sum_sdiff_sub_sum_sdiff

theorem balanced (h : Masks A X z) (r) (hr : r ∈ h.rows) : r.1.card = r.2.card := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  have a := card_sdiff_add_card_inter (h.left i) (h.right i)
  have b := card_sdiff_add_card_inter (h.right i) (h.left i)
  rw [inter_comm,h.length i hi] at a
  unfold signs
  dsimp only
  omega

theorem crossing (h : Masks A X z) (board : Board A) :
    Crossing h.rows Prod.fst Prod.snd :=
  h.fixed.crossing_of_balanced board.valid h.balanced

theorem residual_cross (h : Masks A X z) (board : Board A) (freeze : h.Frozen B) :
    Crossing h.rows (pos B) (neg B) := by
  apply (h.crossing board).strip
  intro r hr t ht x hp hn xb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  obtain ⟨li,ri⟩ := mem_sdiff.mp hp
  obtain ⟨rj,lj⟩ := mem_sdiff.mp hn
  rcases freeze i hi j hj x xb with a | b
  · exact lj (a.mp li)
  · exact ri (b.mpr rj)

theorem residual_rows (h : Masks A X z) (board : Board A) (freeze : h.Frozen B) :
    Rows A h.rows (pos B) (neg B) :=
  h.fixed.toRows.trim_of_crossing (C := B) (h.residual_cross board freeze)

theorem residual_disj (h : Masks A X z) (B : Finset (ZMod M)) (r) (hr : r ∈ h.rows) :
    Disjoint (pos B r) (neg B r) := (h.fixed.disj r hr).mono sdiff_subset sdiff_subset

theorem recover (h : Masks A X z) (freeze : h.Frozen B) {i j : ι}
    (hi : i ∈ X) (hj : j ∈ X) (same : h.signs i = h.signs j)
    (free : h.left i \ B = h.left j \ B) : i = j := by
  apply h.unique hi hj
  ext x
  by_cases xb : x ∈ B
  · rcases freeze i hi j hj x xb with eq | eq
    · exact eq
    have e : x ∈ h.left i \ h.right i ↔ x ∈ h.left j \ h.right j :=
      Finset.ext_iff.mp (congrArg Prod.fst same) x
    have d : x ∈ h.right i \ h.left i ↔ x ∈ h.right j \ h.left j :=
      Finset.ext_iff.mp (congrArg Prod.snd same) x
    rw [mem_sdiff,mem_sdiff] at e d
    tauto
  have e := Finset.ext_iff.mp free x
  simpa [xb] using e

def fibers (_h : Masks A X z) (B : Finset (ZMod M)) (r : Rule M) :=
  (A \ B).powerset.filter fun T => Matches (A \ B) T (pos B r) (neg B r)

theorem tags (h : Masks A X z) (freeze : h.Frozen B) :
    X.card ≤ (h.rows.sigma (h.fibers B)).card := by
  apply card_le_card_of_injOn (fun i => ⟨h.signs i,h.left i \ B⟩)
  · intro i hi
    refine mem_sigma.mpr ⟨h.signs_mem hi,mem_filter.mpr ⟨mem_powerset.mpr
      (sdiff_subset_sdiff (h.first i hi) (Subset.refl _)),?_,?_⟩⟩
    · intro x hx
      obtain ⟨a,b⟩ := mem_sdiff.mp (mem_inter.mp hx).1
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,b⟩
    · apply disjoint_left.mpr
      intro x hx hx'
      exact (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (mem_sdiff.mp hx').1
  · intro i hi j hj e
    have a : h.signs i = h.signs j := congrArg Sigma.fst e
    have b : h.left i \ B = h.left j \ B :=
      congrArg (fun p : Σ _ : Rule M, Finset (ZMod M) => p.2) e
    exact h.recover freeze hi hj a b

theorem fiber_card (h : Masks A X z) (B : Finset (ZMod M)) (r) (hr : r ∈ h.rows) :
    ((h.fibers B r).card : ℚ) = 2^(A \ B).card * mass (pos B r).card (neg B r).card := by
  have dis := h.residual_disj B r hr
  have fp : pos B r ⊆ A \ B := sdiff_subset_sdiff (h.fixed.pos r hr) (Subset.refl _)
  have fq : neg B r ⊆ A \ B := sdiff_subset_sdiff (h.fixed.neg r hr) (Subset.refl _)
  have eq := match_mass dis (A \ B)
  rw [sdiff_eq_empty_iff_subset.mpr fp,sdiff_eq_empty_iff_subset.mpr fq,
    card_empty,show mass 0 0 = 1 by norm_num [mass],mul_one] at eq
  rw [fibers,match_count dis,Nat.cast_pow,Nat.cast_ofNat]
  exact eq

/-- Each pinned position contributes its factor one half, even
when that position cancels from the reduced signs. -/
theorem count (h : Masks A X z) (sub : B ⊆ A) (freeze : h.Frozen B) :
    2^B.card * density A X ≤ total h.rows (pos B) (neg B) := by
  have bound : (X.card : ℚ) ≤ (h.rows.sigma (h.fibers B)).card := by
    exact_mod_cast h.tags freeze
  rw [card_sigma,Nat.cast_sum] at bound
  have all : (X.card : ℚ) ≤ 2^(A \ B).card * total h.rows (pos B) (neg B) := by
    rw [total,mul_sum]
    exact bound.trans (sum_le_sum (fun r hr => (h.fiber_card B r hr).le))
  rw [density,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have scaled := mul_le_mul_of_nonneg_left all (show (0:ℚ) ≤ 2^B.card by positivity)
  rw [← mul_assoc,← pow_add,add_comm B.card,card_sdiff_add_card_eq_card sub,mul_comm (2^A.card : ℚ)] at scaled
  exact scaled

end Masks
end
end FormalDomains
