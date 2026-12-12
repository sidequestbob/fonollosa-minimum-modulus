import FormalCenters.Budget
import FormalExchange.Balanced

/-! Crossing and displacement for the high-gap families. -/
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {i j : Inventory M}

def rise : Tags := fun m k => 3 ≤ m ∧ m ≤ 4 ∧ 2 ≤ k ∧ k ≤ 3 ∧ k < m

abbrev flat (A : Finset (ZMod M)) (g : ZMod M) := family A g (band 4 4)
abbrev marked (A : Finset (ZMod M)) (g : ZMod M) := family A g (band 3 2)

def wt (A : Finset (ZMod M)) (g : ZMod M) (i : Inventory M) : ℚ :=
  if i ∈ marked A g then 2 else 1

lemma wt_pos (A : Finset (ZMod M)) (g : ZMod M) (i : Inventory M) :
    0 ≤ wt A g i := by unfold wt; split <;> norm_num

lemma flat_fixed (A : Finset (ZMod M)) (g : ZMod M) :
    Fixed A (flat A g) Prod.fst Prod.snd (-(4*g)) where
  toRows := rows_A A g _
  shift i hi := by
    have e := (mem_band.mp hi).2.displacement
    norm_num [zsmul_eq_mul] at e
    exact e

lemma flat_balanced (hi : i ∈ flat A g) : i.1.card = i.2.card :=
  Nat.add_left_cancel (mem_band.mp hi).2.size

lemma flat_pos (h : Anchor A g) (hi : i ∈ flat A g) : 1 ≤ i.1.card := by
  by_contra! p
  have a := flat_balanced hi
  have e := (flat_fixed A g).shift i hi
  rw [card_eq_zero.mp (show i.1.card = 0 by omega),card_eq_zero.mp (show i.2.card = 0 by omega)] at e
  simp [disp,h.nz] at e

lemma marked_props (h : Anchor A g) (hi : i ∈ marked A g) :
    1 ≤ i.1.card ∧ i.2.card = i.1.card + 1 ∧ disp i.1 i.2 = -(4*g) := by
  have r := (mem_band.mp hi).2
  have s := r.size
  have d := r.displacement
  norm_num [zsmul_eq_mul] at d
  refine ⟨?_,by omega,d⟩
  by_contra! p
  obtain ⟨x,hx⟩ := card_eq_one.mp (show i.2.card = 1 by omega)
  have xA := (rows_A A g (band 3 2)).neg _ hi (show x ∈ i.2 by simp [hx])
  rw [card_eq_zero.mp (show i.1.card = 0 by omega),hx] at d
  have same : x = 4*g := by simpa [disp] using d
  exact h.four (same ▸ xA)

lemma rise_others (hi : i ∈ family A g rise) (unmarked : i ∉ marked A g) :
    (i.2.card = i.1.card + 1 ∧ disp i.1 i.2 = -(5*g)) ∨ i.2.card = i.1.card + 2 := by
  obtain ⟨di,m,k,ty,r⟩ := mem_family.mp hi
  unfold rise at ty
  have s := r.size
  have diff : ¬(m = 3 ∧ k = 2) := fun p => unmarked (mem_family.mpr ⟨di,m,k,p,r⟩)
  by_cases e : k = 2
  · exact .inr (by omega)
  · have m4 : m = 4 := by omega
    have k3 : k = 3 := by omega
    subst m k
    have d := r.displacement
    norm_num [zsmul_eq_mul] at d
    exact .inl ⟨by omega,d⟩

lemma rise_cross (h : Anchor A g) (hv : Valid A) :
    Crossing (family A g rise) Prod.fst Prod.snd :=
  family_cross h hv (by unfold rise; intros; omega)

lemma rise_pin (h : Anchor A g) (hv : Valid A) (hj : j ∈ flat A g) (one : j.1.card = 1) :
    ∃ a, ∀ i ∈ family A g rise, a ∈ i.2 := by
  obtain ⟨a,ha⟩ := card_eq_one.mp one
  refine ⟨a,?_⟩
  intro i hi
  obtain ⟨_,m,k,ty,r⟩ := mem_family.mp hi
  unfold rise at ty
  by_contra hn
  have d : Disjoint j.1 i.2 := by simp [ha,hn]
  have := ((mem_band.mp hj).2.force h hv r (by omega) (by omega) d).2.1
  omega

lemma rise_pos (h : Anchor A g) (hv : Valid A) (hj : j ∈ flat A g)
    (hi : i ∈ family A g rise) (gain : i.2.card = i.1.card + 1) : 1 ≤ i.1.card := by
  by_cases hi' : i ∈ marked A g
  · exact (marked_props h hi').1
  obtain ⟨di,m,k,ty,r⟩ := mem_family.mp hi
  unfold rise at ty
  have s := r.size
  have diff : ¬(m = 3 ∧ k = 2) := fun p => hi' (mem_family.mpr ⟨di,m,k,p,r⟩)
  by_contra! p
  have d : Disjoint i.1 j.2 := by rw [card_eq_zero.mp (show i.1.card = 0 by omega)]; simp
  have := (r.force h hv (mem_band.mp hj).2 (by omega) (by omega) d).2.1
  omega

lemma cover_high (A : Finset (ZMod M)) (g : ZMod M) {S T : Finset (ZMod M)} {m k : ℕ}
    (r : Rule A g m k S T) (big : 2 ≤ k) (short : m ≤ 4) (high : highTag m k) :
    5 - (m:ℚ) ≤ cover (flat A g) (unitWt M) S + cover (family A g rise) (wt A g) S := by
  unfold highTag at high
  by_cases eq : k = 4
  · have four : m = 4 := by omega
    subst m k
    norm_num
    exact le_add_of_le_of_nonneg
      (cover_rule unitWt_pos (r.member (tags:=band 4 4) ⟨rfl,rfl⟩))
      (cover_nonneg _ _ (wt_pos A g))
  · have hr : rise m k := by unfold rise; omega
    have hit := cover_rule (wt_pos A g) (r.member hr)
    refine le_add_of_nonneg_of_le (cover_nonneg _ _ unitWt_pos) (le_trans ?_ hit)
    by_cases three : m = 3
    · have hC := r.member (tags:=band 3 2) ⟨three,by omega⟩
      rw [wt,if_pos hC,three]
      norm_num
    · have four : m = 4 := by omega
      rw [four,wt]
      split <;> norm_num

end
end FormalCenters
