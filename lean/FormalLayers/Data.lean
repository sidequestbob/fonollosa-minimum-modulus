import FormalLayers.Family
import Mathlib.Data.Nat.Choose.Central

/-! Concrete variables for the length-layer part of the proof. Only the
fractions p, the class-wise higher masses and T are supplied by the separate
exchange classification. The ambient group is arbitrary and finite here. -/
namespace FormalLayers

open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A U V S : Finset G} {a b z : G} {s k h : ℕ}

def N (n : ℕ) : ℝ := (2:ℝ)^n

lemma N_pos (n : ℕ) : 0 < N n := by unfold N; positivity

/-- Sums of ordinary masks. -/
def ordinary (A : Finset G) (s : ℕ) : Finset G :=
  (A.powersetCard s).image (fun S => S.val.sum)

def plain (A : Finset G) (s : ℕ) (z : G) : Finset G :=
  pivots A (z,s)

def triple (A : Finset G) (s : ℕ) (z : G) : Finset G :=
  A.filter fun b => ∃ V : Finset G, V ⊆ A ∧ b ∈ V ∧ dblStamp b V = (z,s)

def unused (A : Finset G) (s : ℕ) (z : G) : Finset G :=
  A.filter fun a => ¬ Used A a (z,s)

def used (A : Finset G) (s : ℕ) (z : G) : Finset G :=
  A.filter fun a => Used A a (z,s)

def unusedNum (A : Finset G) (k : ℕ) : ℕ :=
  ∑ S ∈ A.powersetCard k, ∑ b ∈ S, (unused A (k+1) (stamp S b).1).card

def sampleSize (n k : ℕ) : ℕ := n * (n-1) * (n-2).choose (k-1)

def qValue (A : Finset G) (k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k < A.card then (unusedNum A k : ℝ) / sampleSize A.card k else 0

variable [Fintype G]

def sums (A : Finset G) (s : ℕ) : Finset G :=
  univ.filter fun z => ∃ w : Multiset G, FormalCuts.Supported A w ∧ wordVal w = (z,s)

/-- By uniqueness these are exactly the sums with a repeated representative. -/
def repeated (A : Finset G) (s : ℕ) : Finset G := sums A s \ ordinary A s

def bucket (A : Finset G) (s x y : ℕ) : Finset G :=
  (repeated A s).filter fun z => (plain A s z).card = x ∧ (triple A s z).card = y

def vacancyNum (A : Finset G) (s x : ℕ) : ℕ :=
  ∑ z ∈ repeated A s with (plain A s z).card = x, (unused A s z).card

def uValue (A : Finset G) (s : ℕ) : ℝ :=
  ((repeated A s).card : ℝ) / N A.card

def zValue (A : Finset G) (s x y : ℕ) : ℝ :=
  ((bucket A s x y).card : ℝ) / N A.card

def vValue (A : Finset G) (s x : ℕ) : ℝ :=
  (vacancyNum A s x : ℝ) / (A.card * N A.card)

/-- The exchange and length coordinates are fixed by the actual set. -/
def withLayers (A : Finset G) (x : Var → ℝ) : Var → ℝ
  | .exchange t r => exchangeMass A t r
  | .U s => uValue A s
  | .q k => qValue A k
  | .vacancy s i => vValue A s i
  | .Z s i j => zValue A s i j
  | v => x v

omit [Fintype G] in
lemma ordinary_iff : z ∈ ordinary A s ↔ ∃ U ⊆ A, U.card = s ∧ U.val.sum = z := by
  simp only [ordinary,mem_image,mem_powersetCard]
  exact ⟨fun ⟨u,⟨h,k⟩,e⟩ => ⟨u,h,k,e⟩,fun ⟨u,h,k,e⟩ => ⟨u,⟨h,k⟩,e⟩⟩

omit [Fintype G] [DecidableEq G] in
lemma wordVal_subset (hs : S.card = s) (hz : S.val.sum = z) : wordVal S.val = (z,s) :=
  Prod.ext hz hs

omit [Fintype G] in
lemma ordinary_card (hv : UniqueSums A) (s : ℕ) :
    (ordinary A s).card = A.card.choose s := by
  unfold ordinary
  rw [card_image_of_injOn,card_powersetCard]
  intro U hu V hv' he
  obtain ⟨hU,hUc⟩ := mem_powersetCard.mp hu
  obtain ⟨hV,hVc⟩ := mem_powersetCard.mp hv'
  exact same_subset hv hU hV (Prod.ext he (hUc.trans hVc.symm))

omit [DecidableEq G] in
lemma sums_iff : z ∈ sums A s ↔
    ∃ w : Multiset G, FormalCuts.Supported A w ∧ wordVal w = (z,s) := by
  simp [sums]

lemma ordinary_subset (A : Finset G) (s : ℕ) : ordinary A s ⊆ sums A s := by
  intro z hz
  obtain ⟨U,hu,hc,e⟩ := ordinary_iff.mp hz
  exact sums_iff.mpr ⟨U.val, FormalCuts.Supported.of_sub hu, wordVal_subset hc e⟩

theorem repeated_iff (hv : UniqueSums A) :
    z ∈ repeated A s ↔
    ∃ w : Multiset G, FormalCuts.Supported A w ∧ ¬w.Nodup ∧ wordVal w = (z,s) := by
  constructor
  · intro hz
    obtain ⟨hz,ho⟩ := mem_sdiff.mp hz
    obtain ⟨w,hw,he⟩ := sums_iff.mp hz
    refine ⟨w,hw,fun h => ho ?_,he⟩
    exact ordinary_iff.mpr ⟨⟨w,h⟩,fun {_} hx => hw _ hx,
      congrArg Prod.snd he,congrArg Prod.fst he⟩
  · rintro ⟨w,hw,hd,he⟩
    refine mem_sdiff.mpr ⟨sums_iff.mpr ⟨w,hw,he⟩,fun ho => hd ?_⟩
    obtain ⟨U,hu,hc,e⟩ := ordinary_iff.mp ho
    have eq := hv (val_le_iff.mpr hu) hw ((wordVal_subset hc e).trans he.symm)
    exact eq ▸ U.nodup

theorem layer_card (hv : UniqueSums A) (s : ℕ) :
    (sums A s).card = A.card.choose s + (repeated A s).card := by
  rw [← ordinary_card hv s,add_comm]
  exact (card_sdiff_add_card_eq_card (ordinary_subset A s)).symm

lemma repeated_disjoint (hv : UniqueSums A) (hs : s ≤ A.card) :
    Disjoint (repeated A s) ((sums A (A.card-s)).image (A.val.sum - ·)) := by
  refine disjoint_left.mpr ?_
  intro z hz hw
  obtain ⟨v,hvA,hd,hv'⟩ := (repeated_iff hv).mp hz
  obtain ⟨y,hy,hyz⟩ := mem_image.mp hw
  obtain ⟨w,hwA,hw'⟩ := sums_iff.mp hy
  have eq : wordVal A.val = wordVal (v+w) := by
    rw [val_add_word,hv',hw',← hyz]
    exact Prod.ext (sub_add_cancel _ _).symm (Nat.add_sub_of_le hs).symm
  have hh := hv le_rfl (hvA.add hwA) eq
  exact hd (Multiset.nodup_of_le (hh.symm ▸ Multiset.le_add_right v w) A.nodup)

/-- L1 in integer form. -/
theorem opposite_card (hv : UniqueSums A) (hs : s ≤ A.card) :
    (repeated A s).card + (repeated A (A.card-s)).card + A.card.choose s ≤ Fintype.card G := by
  have hh := card_le_univ
    (repeated A s ∪ (sums A (A.card-s)).image (A.val.sum - ·))
  have hi : Function.Injective (fun y => A.val.sum - y) := fun _ _ he => sub_right_injective he
  rw [card_union_of_disjoint (repeated_disjoint hv hs),card_image_of_injective _ hi,
    layer_card hv, Nat.choose_symm hs] at hh
  omega

theorem middle_card (hv : UniqueSums A) (hm : Fintype.card G < 2^A.card)
    (hs : 2*s = A.card) (hpos : 0 < s) :
    2*(repeated A s).card + A.card.choose s + 1 < 2^A.card := by
  have h := (opposite_card hv (show s ≤ A.card by omega)).trans_lt hm
  rw [show A.card-s = s by omega] at h
  obtain ⟨k,hk⟩ : 2 ∣ A.card.choose s := by
    rw [← hs]
    exact Nat.two_dvd_centralBinom_of_one_le hpos
  have he : 2 ∣ (2:ℕ)^A.card := dvd_pow_self 2 (by omega)
  obtain ⟨t,ht⟩ := he
  omega

end
#print axioms opposite_card
#print axioms middle_card
end FormalLayers
