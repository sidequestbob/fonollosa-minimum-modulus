import FormalLayers.Profile

/-! Length layers, including all moment types, pivot tails and cut/deletion
rows. We substitute the fixed upper bound ρ = (2^n-1)/2^n directly. -/
namespace FormalLayers

def low (n : ℕ) : ℕ :=
  max 2 (n / 2 - if n ≤ 45 then 5 else if n ≤ 80 then 10 else 13)

def high (n : ℕ) : ℕ := (n+1)/2+1

def lengths (n : ℕ) : List ℕ := List.range' (low n) (high n+1-low n)

def cuts (n : ℕ) : List ℕ := List.range' (low n) (n+1-2*low n)

/-- L2, restoring a common part of the two masks. Guard before subtracting
natural-number indices to implement the zero convention on negative ranks. -/
def restorations (n s t r i : ℕ) : ℕ :=
  if t ≤ i ∧ r+i+2 ≤ s+t then binom (2-t) (i-t) * binom (n+t-2-2*r) (s+t-r-i-2)
  else 0

def momentTerms (n t r s : ℕ) : C :=
  [0,1,2].filterMap fun i =>
    let count := restorations n s t r i
    if count = 0 then none
    else some (e (.moment s i) (-↑(pairs n * 4^r * count)) (2^n))

/-- The factor 4^r reverses the mass normalization in R. -/
def edgeTerms (n r k : ℕ) : C :=
  if r+1 ≤ k ∧ k+r+1 ≤ n then
    let num : ℤ := ↑(4^r * binom (n-2*r-2) (k-r-1))
    let den := binom (n-2) (k-1)
    (if 2*k ≤ n then [e (.complement k) (-num) den] else []) ++
    (if low n < k then [e (.deletion k) (r*num) den] else [])
  else []

def exchangeTerms (n t r : ℕ) : C :=
  [e (.rank t r) (-1)] ++
  (lengths n).flatMap (momentTerms n t r) ++
  (if t = 0 then (cuts n).flatMap (edgeTerms n r) else [])

def exchangeBlocks (n : ℕ) : List Part :=
  (ranks n).map fun z => .scalar (.exchange z.1 z.2) (exchangeTerms n z.1 z.2)

/-- L1 and its parity strengthening, the support bound, and L3. -/
def uTerms (n s : ℕ) : C :=
  [e (.support s) (-1)] ++
  (if low n ≤ n-s ∧ n-s ≤ high n then
    [e (.opposite (min s (n-s))) (if 2*s = n then 2 else 1)] else []) ++
  (if 2*s = n then [e .middle 2] else []) ++
  (if low n < s then [e (.growth s) (-1)] else []) ++
  (if s < high n then [e (.growth (s+1)) 1] else [])

/-- L4 through L6. -/
def qTerms (n k : ℕ) : C :=
  [e (.complement (min k (n-k))) (if 2*k = n then -2 else -1)] ++
  (if k < high n then
    [e (.uses (k+1)) (-↑(n * binom (n-1) (k-1) * (n-k))) (2^n)] else []) ++
  (if low n < k then [e (.deletion k) ↑(k-1)] else []) ++
  (if k < n-low n then [e (.deletion (k+1)) (-(k : ℤ))] else [])

def vacancyBlocks (n s : ℕ) : List Part :=
  if low n < s then
    (List.range' 1 (n-s+1)).map fun x =>
      .scalar (.vacancy s x) [e (.vacant s x) n, e (.growth s) 1, e (.uses s) ↑(n*x)]
  else []

/-- The pivot tails are deliberately local to three exceptional sizes. -/
def tailTerms (n s x y : ℕ) : C :=
  (if n = 7 ∧ s = 4 ∧ 3 ≤ x then [e .tail7x (-1)] else []) ++
  (if n = 7 ∧ s = 4 ∧ 3 ≤ y then [e .tail7y (-1)] else []) ++
  (if n = 10 ∧ s = 5 ∧ 4 ≤ x then [e .tail10a (-1)] else []) ++
  (if n = 10 ∧ s = 5 ∧ 3 ≤ x ∧ 1 ≤ y then [e .tail10b (-1)] else []) ++
  (if n = 10 ∧ s = 6 ∧ 4 ≤ x then [e .tail10c (-1)] else []) ++
  (if n = 12 ∧ s = 6 ∧ 4 ≤ x then [e .tail12 (-1)] else [])

/-- Constant terms at a given plain pivot count. The only possible change
with y in this column is the extra occupied position at x+y ≥ 2. -/
def zConst (n s x y : ℕ) : C :=
  [e (.support s) 1, e (.plain s) x, e (.moment s 0) (pairs x)] ++
  (if low n < s ∧ 1 ≤ x then
    [e (.vacant s x) (↑(x+(s-2)) - (n : ℤ) + if 2 ≤ x+y then 1 else 0)]
   else [])

def zSingle (n s x y : ℕ) : Part :=
  .scalar (.Z s x y) (zConst n s x y ++
    [e (.triple s) y, e (.moment s 1) ↑(x*y), e (.moment s 2) (pairs y)] ++
    tailTerms n s x y)

def zRun (n s x start count : ℕ) : Part :=
  .run start count (.Z s x) (zConst n s x start)
    [e (.triple s) 1, e (.moment s 1) x] [e (.moment s 2) 1 2]

def zSlice (n s x : ℕ) : List Part :=
  let first := if x = 0 then 1 else 0
  let count := n+1-x-first
  if n = 7 ∨ n = 10 ∨ n = 12 then
    (List.range' first count).map (zSingle n s x)
  else if x = 1 then [zSingle n s x 0, zRun n s x 1 (n-x)]
  else [zRun n s x first count]

def zBlocks (n s : ℕ) : List Part :=
  if s = 2 then [zSingle n s 1 0]
  else (List.range (n-s+2)).flatMap (zSlice n s)

def layerBlocks (n s : ℕ) : List Part :=
  .scalar (.U s) (uTerms n s) :: (vacancyBlocks n s ++ zBlocks n s)

/-- Negatives of the right-hand sides, including the fixed value of ρ. -/
def layerConstant (n s : ℕ) : C :=
  let N : ℕ := 2^n
  let h := s-2
  let opp : ℤ := ↑(binom n s) + 1 - (N : ℤ)
  [e (.plain s) (-↑(n * binom (n-1) h)) N] ++
  (if 1 ≤ h then [e (.triple s) (-↑(n * binom (n-1) (h-1))) N] else []) ++
  (if s ≤ n-s ∧ n-s ≤ high n then [e (.opposite s) opp N] else []) ++
  (if 2*s = n then [e .middle (opp+1) N] else []) ++
  (if low n < s then [e (.growth s) (binom (n-1) h) N] else [])

def constants (n : ℕ) : C :=
  profileConstant n ++ (lengths n).flatMap (layerConstant n) ++
  ((cuts n).filter fun k => decide (2*k ≤ n)).map fun k => e (.complement k) 1

def matrix (n : ℕ) : System Row Var :=
  ⟨Row.eqn, constants n, profileBlocks n ++ exchangeBlocks n ++
    (lengths n).flatMap (layerBlocks n) ++ (cuts n).map fun k => .scalar (.q k) (qTerms n k)⟩

/-- Bounded, normalized fractions satisfying the displayed profile and layer
constraints in sections 6 and 8. This condition is the interface still needed
from the combinatorial argument. -/
def Profile (n : ℕ) (x : Var → ℝ) : Prop := (matrix n).Feasible x

theorem of_score (n : ℕ) (w : Row → ℤ) (hp : 0 < (matrix n).score w) :
    ∀ x, ¬Profile n x := (matrix n).refute w hp

#print axioms of_score
end FormalLayers
