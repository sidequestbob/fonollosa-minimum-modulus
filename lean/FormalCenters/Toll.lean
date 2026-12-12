import FormalCenters.Measures

/-! A deficit estimate with six prescribed independent outputs, using both gap endpoints. -/
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

def toll (K S : Finset (ZMod M)) : ℚ :=
  3/2 * prescribed ∅ K S + ∑ x ∈ K, 1/2 * prescribed {x} (K.erase x) S

lemma toll_nonneg (K S : Finset (ZMod M)) : 0 ≤ toll K S :=
  add_nonneg (mul_nonneg (by norm_num) (prescribed_nonneg ..))
    (sum_nonneg fun _ _ => mul_nonneg (by norm_num) (prescribed_nonneg ..))

lemma toll_lower (K S : Finset (ZMod M)) :
    3/2 - ((K ∩ S).card : ℚ) ≤ toll K S := by
  by_cases many : 2 ≤ (K ∩ S).card
  · have h : (2:ℚ) ≤ (K ∩ S).card := by exact_mod_cast many
    linarith [toll_nonneg K S]
  have pos (x : ZMod M) (_ : x ∈ K) : 0 ≤ 1/2 * prescribed {x} (K.erase x) S :=
    mul_nonneg (by norm_num) (prescribed_nonneg ..)
  unfold toll
  by_cases dj : Disjoint S K
  · have e : prescribed ∅ K S = 1 := by simp [prescribed,dj]
    rw [e]
    linarith [sum_nonneg pos, Nat.cast_nonneg (α:=ℚ) (K ∩ S).card]
  obtain ⟨x,hx,hk⟩ := not_disjoint_iff.mp dj
  have one : (K ∩ S).card = 1 := by
    have := card_pos.mpr (show (K ∩ S).Nonempty from ⟨x,mem_inter.mpr ⟨hk,hx⟩⟩)
    omega
  have dj' : Disjoint S (K.erase x) := by
    apply disjoint_left.mpr
    intro y hy he
    obtain ⟨ne,hK⟩ := mem_erase.mp he
    have := one_lt_card.mpr
      (show ∃ a ∈ K ∩ S, ∃ b ∈ K ∩ S, a ≠ b from
        ⟨y,mem_inter.mpr ⟨hK,hy⟩,x,mem_inter.mpr ⟨hk,hx⟩,ne⟩)
    omega
  have b := single_le_sum pos hk
  have e : prescribed {x} (K.erase x) S = 1 := by simp [prescribed,hx,dj']
  rw [e] at b
  rw [one,Nat.cast_one]
  linarith [prescribed_nonneg ∅ K S]

lemma sum_toll (sub : K ⊆ E) (size : K.card = 6) :
    (∑ S : Mask E, toll K S.val) = 9/128 * 2^E.card := by
  unfold toll
  rw [sum_add_distrib,← mul_sum,sum_prescribed (empty_subset _) sub (by simp),sum_comm]
  have each (x : ZMod M) (hx : x ∈ K) :
      (∑ S : Mask E, 1/2 * prescribed {x} (K.erase x) S.val) = 1/128 * 2^E.card := by
    have sz := card_erase_add_one hx
    rw [← mul_sum,sum_prescribed (singleton_subset_iff.mpr (sub hx))
      ((erase_subset x K).trans sub) (by simp),show (K.erase x).card = 5 by omega]
    norm_num [mass]
    ring
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,size]
  norm_num [mass]
  ring

def flipMask (E : Finset (ZMod M)) (S : Mask E) : Mask E :=
  ⟨E\S.val,mem_powerset.mpr sdiff_subset⟩

lemma flip_flip (E : Finset (ZMod M)) (S : Mask E) :
    flipMask E (flipMask E S) = S := by
  apply Subtype.ext
  change E\(E\S.val) = S.val
  ext x
  rw [mem_sdiff,mem_sdiff]
  exact ⟨fun h => Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩,fun h => ⟨mem_powerset.mp S.prop h,fun a => a.2 h⟩⟩

def complementPerm (E : Finset (ZMod M)) : Equiv.Perm (Mask E) :=
  ⟨flipMask E,flipMask E,flip_flip E,flip_flip E⟩

lemma endpoints_toll (sub : K ⊆ E) (size : K.card = 6) (f : Equiv.Perm (Mask E)) :
    (∑ S : Mask E, (toll K (E\S.val) + toll K (f S).val)) = 9/64 * 2^E.card := by
  change (∑ S, (toll K (complementPerm E S).val + toll K (f S).val)) = _
  rw [sum_add_distrib,Equiv.sum_comp (complementPerm E) (fun S => toll K S.val),
    Equiv.sum_comp f (fun S => toll K S.val),sum_toll sub size]
  ring

end
end FormalCenters
