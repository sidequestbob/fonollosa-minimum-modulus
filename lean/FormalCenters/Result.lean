import FormalCenters.Bound
import FormalRows.Weighted
import FormalExchange.Standard
import FormalReduction.Path

/-! The full center lemma and the classification at all sizes from 100 onward. -/
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable [NeZero M]

theorem center_costs (board : Board A) : CenterCosts A where
  sharp := sharp_of_board board
  general g h := weighted_high (C:=marked A g) (z:=-(4*g)) (z':=-(5*g))
    (rows_A A g rise) board (rise_cross h board.valid) (fun _ _ => marked_props h)
    (fun _ hi => rise_others hi)
  pinned g h _i hi one := weighted_pinned (C:=marked A g) (z:=-(4*g)) (z':=-(5*g))
    (rows_A A g rise) board (rise_cross h board.valid) (fun _ _ => marked_props h)
    (fun _ hj => rise_others hj) (rise_pin h board.valid hi one)
    (fun _ hj => rise_pos h board.valid hi hj)

theorem centers_of_no_four (board : Board A) (short : M < 2^A.card) (noFour : NoFour A) :
    SixBound A ∧ FewPaths A :=
  centers board short noFour fun c => center_costs (shift_board board c)

def BasicForms (A : Finset (ZMod M)) : Prop :=
  (M+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card M)) ∨ EvenException A

theorem no_four_of_nonbasic (board : Board A) (short : M < 2^A.card) (miss : ¬ BasicForms A) :
    NoFour A := by
  intro c b hb ha hd nd
  let g := b-c
  have e : [g,2*g,4*g,8*g].map (·+c) =
      [b,step c b,step c (step c b),step c (step c (step c b))] := by
    simp only [g,List.map_cons,List.map_nil,List.cons.injEq,step]
    exact ⟨by ring,by ring,by ring,by ring,trivial⟩
  have inside (x : ZMod M) (hx : x ∈ [g,2*g,4*g,8*g]) : x+c ∈ A := by
    have mem := List.mem_map_of_mem (f:=fun a => a+c) hx
    rw [e] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    exact mem.elim (fun h => h.symm ▸ (mem_domain.mp hb).1) (fun h =>
      h.elim (fun k => k.symm ▸ (mem_domain.mp hb).2) (fun k =>
        k.elim (fun t => t.symm ▸ (mem_domain.mp ha).2) (fun t => t.symm ▸ (mem_domain.mp hd).2)))
  have nodup : [g,2*g,4*g,8*g].Nodup := List.Nodup.of_map (fun a => a+c) (by rwa [e])
  exact miss (four_path_classification short board.valid
    (fun _ hx _ hy s => board.double _ hx _ hy s) inside nodup)

theorem basic_large (board : Board A) (short : M < 2^A.card) (size : 100 ≤ A.card) :
    BasicForms A := by
  by_contra miss
  obtain ⟨c,many⟩ := nine_of_large board size short.le
  have := (centers_of_no_four board short (no_four_of_nonbasic board short miss)).1 c
  omega

end
#print axioms centers_of_no_four
#print axioms basic_large
end FormalCenters
