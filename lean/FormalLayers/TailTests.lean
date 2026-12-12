import FormalLayers.Indices

/-! Tiny directed-graph tests for the exceptional layers. Vertices use
indices 0 through n-1. A witness is a collection of distinct vertex sets
with the prescribed size and at least the two required pivot counts. -/
namespace FormalLayers
open Finset

abbrev Graph := Finset (ℕ × ℕ)

def inputs (E : Graph) (W : Finset ℕ) := (E.filter (fun e => e.2 ∈ W)).image Prod.fst

def witnessesTail (E : Graph) (n s a b k : ℕ) (B : Finset (Finset ℕ)) : Prop :=
  k ≤ B.card ∧ ∀ W ∈ B, W ⊆ range n ∧ W.card+1 = s ∧
    a ≤ (inputs E W \ W).card ∧ b ≤ (inputs E W ∩ W).card

instance (E : Graph) (n s a b k : ℕ) (B : Finset (Finset ℕ)) :
    Decidable (witnessesTail E n s a b k B) := by
  unfold witnessesTail
  infer_instance

def triangleGraph : Graph := {(0,1),(1,2),(2,0),(3,5),(4,6)}

def zeroGraph : Graph := {(0,6),(1,7),(2,8),(3,9),(4,10),(5,11)}
def oneGraph : Graph := {(0,1),(1,6),(2,7),(3,8),(4,9),(5,10)}
def twoGraph : Graph := {(0,2),(1,3),(2,6),(3,7),(4,8),(5,9)}

end FormalLayers
