import FormalReduction.Reduction
import EndpointWitnesses

namespace Research.Modulus.Small
open Finset

/-- Cyclic rotation before discarding unused high bits. -/
def shiftMask (N mask a : ℕ) : ℕ :=
  (mask <<< a) ||| (mask >>> (N-a))

def shifts (N mask : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: xs => shiftMask N mask a ||| shifts N mask xs

def layer (N : ℕ) (xs : List ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => shifts N (layer N xs k) xs

def accepts (N : ℕ) (xs : List ℕ) : Bool :=
  xs.all (fun a => !(layer N (xs.erase a) xs.length).testBit (xs.sum % N))

/-- Enumerate anchored lists of length k+1 in increasing order,
rejecting an extension as soon as its current prefix is invalid. -/
def anchored (N : ℕ) : ℕ → List (List ℕ)
  | 0 => [[0]]
  | k+1 => (anchored N k).flatMap fun pre =>
      let lo := pre.getLast?.getD 0 + 1
      (List.range' lo (N-lo)).filterMap fun x =>
        let l := pre ++ [x]
        if accepts N l then some l else none

/-- Witness an affine image of the first powers. The images of the
first two powers determine the multiplier. -/
def binaryTest (N : ℕ) (xs : List ℕ) : Bool :=
  xs.any fun y => xs.any fun z =>
    let u := (z + N - y) % N
    Nat.gcd u N == 1 && (List.range xs.length).all (fun i => (u*(2^i-1)+y)%N ∈ xs)

/-- Each lower label has two possible representatives. -/
def choices (m : ℕ) : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs => (choices m xs).flatMap fun ys => [x::ys, (x+m)::ys]

/-- After translating a split to zero, its upper mate m must also
be present. The list chosen here represents the labels other than m. -/
def liftTest (m : ℕ) (xs : List ℕ) : Bool :=
  (choices m xs).any fun ys => accepts (2*m) (m::ys)

/-- For five labels we need to classify only those boards which
come from a valid six-label board with a split at zero. -/
def classified (m : ℕ) : Bool :=
  (anchored m 4).all fun xs => binaryTest m xs || !liftTest m xs

/-- All direct small minima only require emptiness. -/
def emptyRange (k a c : ℕ) : Bool :=
  (List.range' a c).all fun N => (anchored N k).isEmpty
end Research.Modulus.Small
