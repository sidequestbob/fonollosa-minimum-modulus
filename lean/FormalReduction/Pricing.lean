import FormalReduction.Comparisons

/-!
Scalar part of the four-label transfer. A family of size at least
four is handled by aggregate estimates. Families of size two and
three are ordered with a largest deletion count first. This leaves
only a finite system of arithmetic tests on the move types.
-/

namespace Research.Modulus.Path

def low : Step := (13,-1)
def red : Step := (12,0)
def high : Step := (15,1)

def primary : List Step := [(12,-1),red,low,(14,0),(15,0),high]

def weight (a : Step) : ℕ :=
  if a = red then 5 else if a = high then 4 else
  if a = (12,-1) ∨ a = (14,0) then 2 else if a = low ∨ a = (15,0) then 1 else 0

def Secondary (a : Step) : Prop := a = (26,2) ∨ a = (29,3)

instance (a : Step) : Decidable (Secondary a) := by unfold Secondary; infer_instance

def cost (a : Step) := a.1 - 16 - 2*a.2

/-- At cost 16 and above reserve five units for secondary receipts. -/
def allowance (a : Step) : ℤ := cost a + weight a - if 16 ≤ cost a then 5 else 0

def boost (a : Step) (k : ℕ) : ℕ :=
  if Secondary a ∧ a.2 < k then 1 else 0

def budget (a : Step) (k : ℕ) : ℚ := (allowance a : ℚ) + boost a k

def largeCap (a : Step) : ℕ := if a = low then 1 else if a = high then 8 else 7

def hit (a b : Step) : ℤ := if Test a b then 1 else 0

/-- Directed tests count additions, and a joint test gives an extra
deletion. For the distinguished first sibling we can use the stronger
equal-type bound when both siblings have type (12,0). -/
def denTwo (first : Bool) (t a b : Step) : ℕ :=
  max (if Joint a b t ∨ (first = true ∧ a = red ∧ b = red) then 2 else 1)
      (hit a b - a.2).toNat

/-- The extra three-way saving is used only for the first sibling
and only on homogeneous triples. -/
def special (first : Bool) (t a b c : Step) : ℕ :=
  if first = true ∧ a = red ∧ b = red ∧ c = red ∧ Joint a b t then 3 else
  if first = true ∧ a = high ∧ b = high ∧ c = high then 2 else 1

def denThree (first : Bool) (t a b c : Step) : ℕ :=
  max (special first t a b c)
    (max (if Joint a b t ∨ Joint a c t then 2 else 1)
      (hit a b + hit a c - a.2).toNat)

def fee (a : Step) (p : ℕ) : ℚ := (weight a : ℚ) / p

def billTwo (t a b : Step) : ℚ :=
  fee a (denTwo true t a b) + fee b (denTwo false t b a)

def billThree (t a b c : Step) : ℚ :=
  fee a (denThree true t a b c) + fee b (denThree false t b a c) +
    fee c (denThree false t c a b)

/-- A finite family of inequalities. All orders of the first,
second and third types are considered, including repetitions. -/
def Fits (t : Step) : Prop :=
  0 ≤ allowance t ∧
  ∀ a ∈ primary, ¬ Test a t →
    (weight a : ℚ) ≤ budget t 1 ∧ (largeCap a : ℚ) ≤ budget t 4 ∧
      ∀ b ∈ primary, ¬ Test b t →
        billTwo t a b ≤ budget t 2 ∧
        ∀ c ∈ primary, ¬ Test c t → billThree t a b c ≤ budget t 3

instance (t : Step) : Decidable (Fits t) := by unfold Fits; infer_instance

def PrimaryFacts (a : Step) : Prop :=
  weight a ≤ 5 ∧ largeCap a ≤ 8 ∧
  (a = high ∨ a.2 ≤ 0) ∧
  (a = low ∨ ∀ b ∈ primary, Test a b) ∧
  (a.2 < 0 ∨ a = high ∨ a = red ∨ a = (14,0) ∨ a = (15,0))

instance (a : Step) : Decidable (PrimaryFacts a) := by unfold PrimaryFacts; infer_instance

theorem primary_facts : ∀ a ∈ primary, PrimaryFacts a := by decide +kernel

theorem secondary_pair {a b : Step} (ha : Secondary a) (hb : Secondary b) : Test a b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem secondary_forces {t : Step} (ht : Secondary t) :
    ∀ a ∈ primary, ¬ Test a t → Test t a := by
  rcases ht with rfl | rfl <;> decide +kernel

theorem weight_off {a : Step} (h : a ∉ primary) : weight a = 0 := by
  simp [primary] at h
  simp [weight,h]

theorem fee_le_weight {a : Step} {p : ℕ} (h : 0 < p) : fee a p ≤ (weight a : ℚ) := by
  have hp : (1 : ℚ) ≤ p := by exact_mod_cast h
  exact div_le_self (by positivity) hp

theorem denTwo_pos (first : Bool) (t a b : Step) : 0 < denTwo first t a b := by
  unfold denTwo
  split <;> omega

theorem denThree_pos (first : Bool) (t a b c : Step) : 0 < denThree first t a b c := by
  unfold denThree
  split <;> omega

theorem budget_mono (a : Step) {k l : ℕ} (h : k ≤ l) : budget a k ≤ budget a l := by
  apply add_le_add_right
  norm_cast
  by_cases hs : Secondary a
  · simp only [boost,hs,true_and]
    split_ifs <;> omega
  · simp [boost,hs]

theorem high_cost_fits {t : Step} (bound : 20 ≤ cost t) : Fits t := by
  have big : 15 ≤ allowance t := by unfold allowance; split <;> omega
  have le (k : ℕ) : (15 : ℚ) ≤ budget t k := by
    have big' : (15 : ℚ) ≤ allowance t := by exact_mod_cast big
    unfold budget
    linarith [show (0 : ℚ) ≤ boost t k by positivity]
  have fee_le (a : Step) (h : a ∈ primary) (p : ℕ) (pos : 0 < p) : fee a p ≤ 5 :=
    (fee_le_weight pos).trans (by exact_mod_cast (primary_facts a h).1)
  refine ⟨by omega,?_⟩
  intro a ha _
  refine ⟨le_trans ?_ (le 1),le_trans ?_ (le 4),?_⟩
  · have := (primary_facts a ha).1
    exact_mod_cast (show weight a ≤ 15 by omega)
  · have := (primary_facts a ha).2.1
    exact_mod_cast (show largeCap a ≤ 15 by omega)
  intro b hb _
  constructor
  · unfold billTwo
    linarith [fee_le a ha _ (denTwo_pos true t a b),fee_le b hb _ (denTwo_pos false t b a),le 2]
  intro c hc _
  unfold billThree
  linarith [fee_le a ha _ (denThree_pos true t a b c),
    fee_le b hb _ (denThree_pos false t b a c),fee_le c hc _ (denThree_pos false t c a b),le 3]

/-- Every remaining receiver lies in this small rectangle. -/
theorem compact_range {t : Step} (hc : cost t < 20) (hf : Feasible t) :
    12 ≤ t.1 ∧ t.1 < 51 ∧ -12 ≤ t.2 ∧ t.2 < 8 := by
  obtain ⟨hm,hd,_⟩ := hf
  unfold cost at hc
  omega

end Research.Modulus.Path
