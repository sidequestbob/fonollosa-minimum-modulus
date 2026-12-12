import FormalLayers.Layers

/-! Compact witness storage. No correctness property of the packing algorithm
is needed for soundness. A tape denotes some integer row weights, and the
kernel must still confirm a strictly positive score for those weights. -/

namespace FormalLayers

def Limit.number : Limit → ℕ
  | .separation => 0
  | .twos => 1
  | .threes => 2
  | .mass => 3
  | .slope => 4
  | .proper => 5
  | .properSep => 6
  | .endpoint => 7
  | .joint => 8

def layerStart (n s : ℕ) := 320 + (n+11)*(s-low n)

def edgeStart (n k : ℕ) := layerStart n (high n+1) + 2*(k-low n)

def Row.slot (n : ℕ) : Row → ℕ
  | .total => 0
  | .helpers => 1
  | .orderThree => 2
  | .siblings => 3
  | .domain => 4
  | .triangle => 5
  | .isolated => 6
  | .last j => 7 + (j-2)
  | .five => 10
  | .six => 11
  | .together => 12
  | .small => 13
  | .noneSix => 14
  | .oneSix => 15
  | .excludeFive => 16
  | .pathMin => 17
  | .pathMax => 18
  | .four => 19
  | .three => 20
  | .middle => 21
  | .tail7x => 22
  | .tail7y => 23
  | .tail10a => 24
  | .tail10b => 25
  | .tail10c => 26
  | .tail12 => 27
  | .cap m j kind => 32 + 9*(8*(m+1).toNat+(j+2).toNat) + kind.number
  | .rank t r => 144 + t*52 + r
  | .opposite s => layerStart n s
  | .support s => layerStart n s + 1
  | .plain s => layerStart n s + 2
  | .triple s => layerStart n s + 3
  | .moment s i => layerStart n s + 4 + i
  | .growth s => layerStart n s + 7
  | .uses s => layerStart n s + 8
  | .vacant s x => layerStart n s + 9 + x
  | .complement k => edgeStart n k
  | .deletion k => edgeStart n k + 1

abbrev Tape := List ℕ

def fetch : Tape → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: xs, k+1 => fetch xs k

def unpack (data : Tape) (i : ℕ) : ℤ :=
  let word := fetch data (i/64)
  let d := word / (2^(52*(i%64))) % (2^52)
  if d%2 = 0 then Int.ofNat (d/2) else -(Int.ofNat (d/2+1))

def read (n : ℕ) (data : Tape) : Row → ℤ :=
  fun row => unpack data (row.slot n)

def pass (n : ℕ) (data : Tape) : Bool :=
  decide (0 < (matrix n).score (read n data))

theorem of_pass (n : ℕ) (t : Tape) (h : pass n t = true) : ∀ x, ¬Profile n x :=
  of_score n (read n t) (of_decide_eq_true h)

#print axioms of_pass
end FormalLayers
