import FormalLayers.LengthProfile

/-! Algebra for reading sparse columns against arbitrary row weights. -/
namespace FormalLayers
open Finset
noncomputable section

def Admissible (w : Row → ℝ) : Prop := ∀ r, Row.eqn r = false → 0 ≤ w r

def gate (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

lemma gate_yes {p : Prop} [Decidable p] (h : p) : gate p = 1 := if_pos h
lemma gate_no {p : Prop} [Decidable p] (h : ¬ p) : gate p = 0 := if_neg h

lemma gate_mul (p : Prop) [Decidable p] (a : ℝ) :
    gate p * a = if p then a else 0 := by
  by_cases h : p <;> simp [gate,h]

lemma gate_and (p q : Prop) [Decidable p] [Decidable q] : gate (p ∧ q) = gate p * gate q := by
  by_cases h : p <;> simp [gate,h]

lemma guarded {p : Prop} [Decidable p] {x : ℝ} (h : p → x ≤ 0) : gate p * x ≤ 0 := by
  rw [gate_mul]
  split <;> first | exact h (by assumption) | exact le_rfl

lemma weight_nonpos {w : Row → ℝ} (hw : Admissible w) (r : Row)
    (hr : Row.eqn r = false) {x : ℝ} (h : x ≤ 0) : w r * x ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (hw r hr) h

lemma guarded_weight {w : Row → ℝ} (hw : Admissible w) (r : Row)
    (hr : Row.eqn r = false) {p : Prop} [Decidable p] {x : ℝ} (h : p → x ≤ 0) :
    gate p * (w r * x) ≤ 0 := guarded fun hp => weight_nonpos hw r hr (h hp)

lemma eval_empty (w : Row → ℝ) : evalCol [] w = 0 := rfl
lemma eval_cons (w : Row → ℝ) (r : Row) (m : ℤ) (d : ℕ) (u : C) :
    evalCol (e r m d :: u) w = (m:ℝ) / d * w r + evalCol u w := by
  simp only [evalCol,e,List.map_cons,List.sum_cons]

lemma eval_append (w : Row → ℝ) (u v : C) :
    evalCol (u ++ v) w = evalCol u w + evalCol v w := by
  simp only [evalCol,List.map_append,List.sum_append]

lemma eval_if (w : Row → ℝ) (p : Prop) [Decidable p] (u v : C) :
    evalCol (if p then u else v) w = if p then evalCol u w else evalCol v w := by
  split <;> rfl

lemma eval_gate (w : Row → ℝ) (p : Prop) [Decidable p] (u : C) :
    evalCol (if p then u else []) w = gate p * evalCol u w := by
  rw [eval_if,gate_mul,eval_empty]

def blockVal (x : Var → ℝ) (w : Row → ℝ) (b : List Part) :=
  (b.map (Block.value x w)).sum

lemma block_nil (x : Var → ℝ) (w : Row → ℝ) : blockVal x w [] = 0 := rfl

lemma block_cons (x : Var → ℝ) (w : Row → ℝ) (g : Part) (b : List Part) :
    blockVal x w (g::b) = Block.value x w g + blockVal x w b := by
  simp only [blockVal,List.map_cons,List.sum_cons]

lemma block_append (x : Var → ℝ) (w : Row → ℝ) (a b : List Part) :
    blockVal x w (a++b) = blockVal x w a + blockVal x w b := by
  simp only [blockVal,List.map_append,List.sum_append]

variable {ι : Type} [DecidableEq ι] {L : List ι}

lemma eval_flat (w : Row → ℝ) (h : L.Nodup) (f : ι → C) :
    evalCol (L.flatMap f) w = ∑ i ∈ L.toFinset, evalCol (f i) w := by
  rw [List.sum_toFinset _ h]
  clear h
  induction L with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,eval_append,ih,List.map_cons,List.sum_cons]

lemma block_flat (x : Var → ℝ) (w : Row → ℝ) (h : L.Nodup) (f : ι → List Part) :
    blockVal x w (L.flatMap f) = ∑ i ∈ L.toFinset, blockVal x w (f i) := by
  rw [List.sum_toFinset _ h]
  clear h
  induction L with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,block_append,ih,List.map_cons,List.sum_cons]

lemma block_map (x : Var → ℝ) (w : Row → ℝ) (h : L.Nodup) (f : ι → Part) :
    blockVal x w (L.map f) = ∑ i ∈ L.toFinset, Block.value x w (f i) := by
  rw [List.sum_toFinset _ h,blockVal,List.map_map]
  rfl

lemma classes_nodup : classes.Nodup := by decide
lemma higher_nodup : higherClasses.Nodup := by decide
lemma lengths_nodup (n : ℕ) : (lengths n).Nodup := List.nodup_range' ..
lemma cuts_nodup (n : ℕ) : (cuts n).Nodup := List.nodup_range' ..

lemma of_admissible {n : ℕ} {x : Var → ℝ} (hx : Bounded x)
    (h : ∀ w, Admissible w → (matrix n).eval x w ≤ 0) : Profile n x := by
  classical
  have hs : Supported ((matrix n).eval x) :=
    (supported_col (matrix n).fixed).add (Supported.sum (matrix n).blocks
      (fun g w => Block.value x w g) fun g => g.supported x)
  obtain ⟨S,hs⟩ := hs
  refine ⟨hx,fun r => ?_⟩
  have hi : Admissible (unitRow r) := by
    intro i _
    unfold unitRow
    split <;> simp
  change if Row.eqn r then _ else _
  split
  · rename_i he
    have hj : Admissible (fun i => -unitRow r i) := by
      intro i hf
      have hne : r ≠ i := fun e => by rw [← e,he] at hf; contradiction
      simp [unitRow,hne]
    have hn := h _ hj
    rw [hs S (Subset.refl _) _,show (∑ i ∈ S, -unitRow r i *
      (matrix n).eval x (unitRow i)) = -(matrix n).eval x (unitRow r) by
        rw [hs S (Subset.refl _) (unitRow r)]
        simp only [neg_mul,sum_neg_distrib]] at hn
    exact le_antisymm (h _ hi) (neg_nonpos.mp hn)
  · exact h _ hi

lemma bounded_profiles {n : ℕ} {x : Var → ℝ} (he : ExchangeProfile n x)
    (hl : LengthProfile n x) : Bounded x := by
  intro v
  cases v with
  | p m j => exact he.fracBounds m j
  | mass m j t r => exact he.massBounds m j t r
  | exchange t r => exact he.exchangeBounds t r
  | tri => exact he.triBounds
  | U s => exact hl.uBounds s
  | q k => exact hl.qBounds k
  | vacancy s i => exact hl.vBounds s i
  | Z s i j => exact hl.zBounds s i j

end
#print axioms of_admissible
end FormalLayers
