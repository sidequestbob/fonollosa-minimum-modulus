import FormalCenters.Rules

/-! Counting sources by prescribing the letters that are present or absent. -/
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

abbrev Mask (E : Finset (ZMod M)) := ↥E.powerset
variable {T : Finset (ZMod M)} {s t : Finset (Inventory M)}
variable {i : Inventory M} {w : Inventory M → ℚ}

lemma cube_size (E : Finset (ZMod M)) : (Fintype.card (Mask E) : ℚ) = 2^E.card := by
  rw [Fintype.card_coe,card_powerset]
  norm_cast

lemma sum_masks (E : Finset (ZMod M)) (f : Finset (ZMod M) → ℚ) :
    (∑ S : Mask E, f S.val) = ∑ S ∈ E.powerset, f S := by
  rw [univ_eq_attach, sum_attach]

def prescribed (P Q S : Finset (ZMod M)) : ℚ := if P ⊆ S ∧ Disjoint S Q then 1 else 0

lemma prescribed_nonneg (P Q S : Finset (ZMod M)) : 0 ≤ prescribed P Q S := by
  unfold prescribed; split <;> norm_num

lemma sum_prescribed (hp : P ⊆ E) (hq : Q ⊆ E) (dj : Disjoint P Q) :
    (∑ S : Mask E, prescribed P Q S.val) = mass P.card Q.card * 2^E.card := by
  have le := card_le_card (union_subset hp hq)
  rw [card_union_of_disjoint dj] at le
  have eq : (∑ S ∈ E.powerset, prescribed P Q S) = ((cylinder E P Q).card : ℚ) := by
    unfold prescribed cylinder
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_masks E (prescribed P Q),eq,cylinder_card hp hq dj,mass]
  push_cast
  have pw := pow_add (2:ℚ) (P.card+Q.card) (E.card-(P.card+Q.card))
  rw [Nat.add_sub_of_le le] at pw
  rw [pw]
  field_simp

def cover (s : Finset (Inventory M)) (w : Inventory M → ℚ) (S : Finset (ZMod M)) :=
  ∑ i ∈ s, w i * prescribed i.1 i.2 S

def measure (s : Finset (Inventory M)) (w : Inventory M → ℚ) :=
  ∑ i ∈ s, w i * mass i.1.card i.2.card

lemma sum_cover (rows : Rows E s Prod.fst Prod.snd) (w : Inventory M → ℚ) :
    (∑ S : Mask E, cover s w S.val) = measure s w * 2^E.card := by
  unfold cover measure
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum,sum_prescribed (rows.pos i hi) (rows.neg i hi) (rows.disj i hi),mul_assoc]

lemma cover_nonneg (s : Finset (Inventory M)) (S : Finset (ZMod M))
    (pos : ∀ i, 0 ≤ w i) : 0 ≤ cover s w S :=
  sum_nonneg fun i _ => mul_nonneg (pos i) (prescribed_nonneg ..)

lemma cover_low (pos : ∀ i, 0 ≤ w i) (hit : i ∈ s) (src : i.1 ⊆ S) (dst : Disjoint S i.2) :
    w i ≤ cover s w S := by
  have h : w i * prescribed i.1 i.2 S = w i := by simp [prescribed,src,dst]
  exact h ▸ (single_le_sum (f:=fun i => w i * prescribed i.1 i.2 S)
    (fun j _ => mul_nonneg (pos j) (prescribed_nonneg ..)) hit)

lemma cover_rule (pos : ∀ i, 0 ≤ w i) (hit : (S\T,T\S) ∈ s) :
    w (S\T,T\S) ≤ cover s w S :=
  cover_low pos hit sdiff_subset (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h)

abbrev unitWt (M : ℕ) : Inventory M → ℚ := fun _ => 1

lemma unitWt_pos (i : Inventory M) : 0 ≤ unitWt M i := zero_le_one

lemma measure_unit (s : Finset (Inventory M)) :
    measure s (unitWt M) = ∑ i ∈ s, mass i.1.card i.2.card := by
  simp [measure,unitWt]

end
end FormalCenters
