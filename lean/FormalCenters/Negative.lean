import FormalCenters.Carries

/-! Uniform classification after two further paths are fixed. -/
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {m k : ℕ} {z : ZMod M}

lemma Three.mid_hit (t : Three A g y z) (le : (mids y z\P).card ≤ 1) :
    ∃ x ∈ mids y z, x ∈ P := by
  have := card_sdiff_add_card_inter (mids y z) P
  rw [t.branches.mid_card] at this
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (mids y z ∩ P).card by omega)
  exact ⟨x,mem_inter.mp hx⟩

lemma Three.score (t : Three A g y z) (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (pos : 2 ≤ m) (low : 2*m ≤ 3+k) :
    (mids y z\P).card + 3*(tips y z\P).card + k + 5 ≤ 3*m := by
  have b := t.branches
  exact r.low_three h hv pos low t.from_g b.separated b.mid_ext b.tip_ext b.low b.high

lemma Three.restrict (t : Three A g y z) (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (dj : Disjoint P Q)
    (pos : 2 ≤ m) (big : 2 ≤ k) (short : m ≤ 4) (low : 2*m ≤ 3+k) :
    m = 4 ∧ 5 ≤ k ∧ k ≤ 7 := by
  have sc := t.score h hv r pos low
  by_cases four : m = 4
  · omega
  have three : m = 3 := by omega
  subst m
  have alt : k = 3 ∨ k = 4 := by omega
  exfalso
  rcases alt with rfl | rfl
  · obtain ⟨x,hx,xp⟩ := t.mid_hit (P:=P) (by omega)
    exact no_equal_three h hv r dj xp (t.branches.step_in x hx)
  · have ml : mids y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have tl : tips y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    exact no_negative_three (y:=y) (z:=z) h hv r dj (ml (by simp [mids])) (ml (by simp [mids]))
      (tl (by simp [tips])) t.to_z t.branches.distinct

lemma Three.strip_two (t : Three A g y z) (h : Anchor A g) (hv : Valid A)
    (r : Rule A g 4 k P Q) (lo : 5 ≤ k) (hi : k ≤ 6) :
    tips y z ⊆ P ∧ 1 ≤ (P\tips y z).card + Q.card := by
  have sc := t.score h hv r (by decide) (by omega)
  have incl : tips y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  refine ⟨incl,?_⟩
  by_cases six : k = 6
  · obtain ⟨x,hx,xp⟩ := t.mid_hit (P:=P) (by omega)
    have one := card_pos.mpr (show (P\tips y z).Nonempty from
      ⟨x,mem_sdiff.mpr ⟨xp,disjoint_left.mp t.branches.separated hx⟩⟩)
    omega
  · have sz := r.size
    have := card_le_card incl
    rw [t.branches.tip_card] at this
    omega

lemma Three.strip_four (t : Three A g y z) (h : Anchor A g) (hv : Valid A)
    (r : Rule A g 4 7 P Q) :
    otherFour y z ⊆ P ∧ 1 ≤ (P\otherFour y z).card + Q.card := by
  have sc := t.score h hv r (by decide) (by decide)
  have ml : mids y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have tl : tips y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have incl : otherFour y z ⊆ P := union_subset ml tl
  have := card_le_card incl
  rw [t.branches.four] at this
  have sz := r.size
  exact ⟨incl,by omega⟩

end
end FormalCenters
