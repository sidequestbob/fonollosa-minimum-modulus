import FormalLayers.Buckets
import FormalLayers.CutMoments
import FormalLayers.ExchangeProfile

/-! The length rows in sum notation, independently of the sparse matrix.
The five moment equations and the uses equation are exact equalities.
All other requirements are inequalities in the directions shown. -/
namespace FormalLayers
open Finset
noncomputable section

def freqZ (n : ℕ) (x : Var → ℝ) (s : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ xySet n s, f p.1 p.2 * x (.Z s p.1 p.2)

def exchangeMoment (n : ℕ) (x : Var → ℝ) (s i : ℕ) : ℝ :=
  ∑ tr ∈ (ranks n).toFinset,
    ((pairs n:ℝ) * 4^tr.2 * (restorations n s tr.1 tr.2 i:ℝ) / N n) *
      x (.exchange tr.1 tr.2)

def edgeFreq (n : ℕ) (x : Var → ℝ) (k : ℕ) (f : ℕ → ℕ) : ℝ :=
  ∑ tr ∈ (ranks n).toFinset,
    ((f tr.2:ℝ) * 4^tr.2 * (edgeChoices n k tr.1 tr.2:ℝ) /
      ((n-2).choose (k-1):ℝ)) * x (.exchange tr.1 tr.2)

def vacCost (n : ℕ) (x : Var → ℝ) (s i : ℕ) : ℝ :=
  freqZ n x s (fun a b => if a=i then (minUsed s a b:ℝ) - n else 0)

def useScale (n s : ℕ) : ℝ :=
  (n:ℝ) * (n-1).choose (s-2) * (n-(s-1):ℕ) / N n

def tailFreq (n : ℕ) (x : Var → ℝ) (s a b : ℕ) : ℝ :=
  freqZ n x s (fun i j => if a ≤ i ∧ b ≤ j then 1 else 0)

structure LengthProfile (n : ℕ) (x : Var → ℝ) : Prop where
  uBounds : ∀ s, inUnit (x (.U s))
  zBounds : ∀ s i j, inUnit (x (.Z s i j))
  vBounds : ∀ s i, inUnit (x (.vacancy s i))
  qBounds : ∀ k, inUnit (x (.q k))
  -- L1
  opposite : ∀ s ∈ firstHalf n, x (.U s) + x (.U (n-s)) + ((n.choose s:ℝ)+1)/N n ≤ 1
  middle : ∀ s ∈ lengthSet n, 2*s = n → 2*x (.U s) + ((n.choose s:ℝ)+2)/N n ≤ 1
  support : ∀ s ∈ lengthSet n, freqZ n x s (fun _ _ => 1) ≤ x (.U s)
  -- first and second moments
  plain : ∀ s ∈ lengthSet n, freqZ n x s (fun i _ => i) =
    (n:ℝ)*(n-1).choose (s-2) / N n
  triple : ∀ s ∈ lengthSet n, freqZ n x s (fun _ j => j) =
    (tripleCount n (s-2):ℝ) / N n
  moment : ∀ s ∈ lengthSet n, ∀ i ∈ ({0,1,2}:Finset ℕ),
    freqZ n x s (fun a b => localMoment i a b) = exchangeMoment n x s i
  -- L3 and L4
  vacant : ∀ s ∈ above n, ∀ i ∈ xSet n s, (n:ℝ) * x (.vacancy s i) + vacCost n x s i ≤ 0
  growth : ∀ s ∈ above n,
    x (.U (s-1)) + ((n-1).choose (s-2):ℝ)/N n +
      (∑ i ∈ xSet n s, x (.vacancy s i)) ≤ x (.U s)
  uses : ∀ s ∈ above n, (∑ i ∈ xSet n s, (n:ℝ)*i*x (.vacancy s i)) =
    useScale n s * x (.q (s-1))
  -- L5 and L6
  complement : ∀ k ∈ cutHalf n,
    1 ≤ x (.q k) + x (.q (n-k)) + edgeFreq n x k (fun _ => 1)
  deletion : ∀ k ∈ afterCut n,
    ((k-1:ℕ):ℝ)*x (.q k) + edgeFreq n x k id ≤ ((k-1:ℕ):ℝ)*x (.q (k-1))

structure TailProfile (n : ℕ) (x : Var → ℝ) : Prop where
  tail7x : n = 7 → 21 * x .tri / N n ≤ tailFreq n x 4 3 0
  tail7y : n = 7 → 7 * x .tri / N n ≤ tailFreq n x 4 0 3
  tail10a : n = 10 → 4 * H6 n x / N n ≤ tailFreq n x 5 4 0
  tail10b : n = 10 → 10 * H6 n x / N n ≤ tailFreq n x 5 3 1
  tail10c : n = 10 → 8 * H6 n x / N n ≤ tailFreq n x 6 4 0
  tail12 : n = 12 →
    (36 * H6 n x - 10 * (pairs n:ℝ) * singleMatch x 4) / N n ≤ tailFreq n x 6 4 0

lemma pairs_pos {n : ℕ} (hn : 2 ≤ n) : 0 < pairs n := by
  rw [pairs_eq]
  exact Nat.choose_pos hn

end
end FormalLayers
