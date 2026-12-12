import FormalCenters.Negative
import FormalCenters.Toll
import FormalCenters.Family

/-! Combining the two low-gap estimates into a common deficit budget. -/
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

def Budget (A : Finset (ZMod M)) (g : ZMod M) (f : Equiv.Perm (Mask (exterior A g)))
    (tags : Tags) (q : ℚ) : Prop :=
  ∃ F : Mask (exterior A g) → ℚ,
    (∀ S, 0 ≤ F S) ∧ (∑ S, F S) ≤ q * 2^(exterior A g).card ∧
    ∀ S m k, Rule A g m k S.val (f S).val → 2 ≤ m → 2 ≤ k → m ≤ 4 → tags m k →
      5 - (m:ℚ) ≤ F S

def lowTag : Tags := fun m k => 2*m ≤ 3+k
def highTag : Tags := fun m k => 3+k < 2*m
def negTag : Tags := fun m k => m = 4 ∧ 5 ≤ k ∧ k ≤ 6

lemma budget_six (h : Anchor A g) (hv : Valid A) (six : LowOutputs A g)
    (f : Equiv.Perm (Mask (exterior A g))) : Budget A g f lowTag (5/32) := by
  obtain ⟨K,incl,out,size⟩ := six
  refine ⟨fun S => toll K (exterior A g\S.val) + toll K (f S).val,
    fun _ => add_nonneg (toll_nonneg ..) (toll_nonneg ..),?_,?_⟩
  · rw [endpoints_toll incl size f]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  intro S m k r pos _ _ low
  have b := r.low_six h hv pos low incl out
  have take : K ∩ (exterior A g\S.val) = K\S.val := by
    ext x
    rw [mem_inter,mem_sdiff,mem_sdiff]
    exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,incl a.1,a.2⟩⟩
  have p := toll_lower K (exterior A g\S.val)
  rw [take] at p
  have q := toll_lower K (f S).val
  have b' : ((K\S.val).card : ℚ) + (K∩(f S).val).card + 2 ≤ m := by
    exact_mod_cast (show (K\S.val).card + (K∩(f S).val).card + 2 ≤ m by omega)
  linarith

variable [NeZero M] {z : ZMod M}

lemma Three.bound_two (t : Three A g y z) (h : Anchor A g) (hv : Valid A) :
    measure (family A g negTag) (unitWt M) ≤ 1/8 := by
  have b := family_strip (tags:=negTag) (K:=tips y z) h hv
    (by unfold negTag; intros; omega) (by
      intro i hi
      obtain ⟨_,m,k,⟨rfl,lo,hi⟩,r⟩ := mem_family.mp hi
      exact t.strip_two h hv r lo hi)
  rw [t.branches.tip_card] at b
  norm_num [mass] at b
  exact b

lemma Three.bound_four (t : Three A g y z) (h : Anchor A g) (hv : Valid A) :
    measure (family A g (band 4 7)) (unitWt M) ≤ 1/32 := by
  have b := family_strip (tags:=band 4 7) (K:=otherFour y z) h hv
    (by unfold band; intros; omega) (fun _ hi => t.strip_four h hv (mem_band.mp hi).2)
  rw [t.branches.four] at b
  norm_num [mass] at b
  exact b

lemma budget_three (h : Anchor A g) (hv : Valid A) (t : Three A g y z)
    (f : Equiv.Perm (Mask (exterior A g))) : Budget A g f lowTag (5/32) := by
  refine ⟨fun S => cover (family A g negTag) (unitWt M) S.val +
    cover (family A g (band 4 7)) (unitWt M) S.val,
    fun _ => add_nonneg (cover_nonneg _ _ unitWt_pos) (cover_nonneg _ _ unitWt_pos),?_,?_⟩
  · rw [sum_add_distrib,sum_cover (family_rows ..),sum_cover (family_rows ..),← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by linarith [t.bound_two h hv,t.bound_four h hv]) (by positivity)
  intro S m k r pos big short low
  have dj : Disjoint (S.val\(f S).val) ((f S).val\S.val) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  obtain ⟨rfl,lo,hi⟩ := t.restrict h hv r.reduce dj pos big short low
  norm_num
  by_cases eq : k = 7
  · exact le_add_of_nonneg_of_le (cover_nonneg _ _ unitWt_pos)
      (cover_rule unitWt_pos (r.member (tags:=band 4 7) ⟨rfl,eq⟩))
  · exact le_add_of_le_of_nonneg
      (cover_rule unitWt_pos (r.member (tags:=negTag) ⟨rfl,lo,by omega⟩))
      (cover_nonneg _ _ unitWt_pos)

lemma budget_low (h : Anchor A g) (hv : Valid A)
    (data : LowOutputs A g ∨ ∃ y z, Three A g y z)
    (f : Equiv.Perm (Mask (exterior A g))) : Budget A g f lowTag (5/32) := by
  rcases data with six | ⟨y,z,t⟩
  · exact budget_six h hv six f
  · exact budget_three h hv t f

end
end FormalCenters
