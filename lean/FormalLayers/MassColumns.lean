import FormalLayers.MissingCaps
import FormalLayers.RankRows

/-! E8 and the final rows of E9 are the only remaining uses of class
masses after the cap and rank terms have been gathered. -/
namespace FormalLayers
open Finset
noncomputable section
variable (x : Var → ℝ) (w : Row → ℝ)

def massExtra (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (m j : ℤ) :=
  gate (m=0 ∧ j=1) * (w .siblings * (2 * countAt n x m j 2)) +
  gate (m = -1 ∧ 2 ≤ j ∧ j ≤ 4) *
    (w (.last j.toNat) * ((2:ℝ)^(j.toNat+2) * properPart n x m j))

def massDue (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) :=
  w .siblings * (2*countAt n x 0 1 2) +
  w (.last 2) * ((2:ℝ)^(2+2:ℕ) * properPart n x (-1) 2) +
  w (.last 3) * ((2:ℝ)^(3+2:ℕ) * properPart n x (-1) 3) +
  w (.last 4) * ((2:ℝ)^(4+2:ℕ) * properPart n x (-1) 4)

lemma massTerms_eq (n : ℕ) (m j : ℤ) :
    (∑ tr ∈ higherRanks n m j, x (.mass m j tr.1 tr.2) *
      evalCol (massTerms m j tr.1 tr.2) w) =
      massRank n x w m j + capMass n x w m j + massExtra n x w m j := by
  simp only [massRank,capMass,massExtra,countAt,properPart,weightedMass,
    mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun tr _ => ?_
  simp only [massTerms,eval_append,eval_cons,eval_gate,eval_empty,Int.cast_pow,
    Int.cast_ofNat,Int.cast_one,Nat.cast_one,div_one,add_zero,← gate_mul,gate_and]
  ring

lemma massExtra_sum (n : ℕ) :
    (∑ c ∈ higherClasses.toFinset, massExtra n x w c.1 c.2) = massDue n x w := by
  rw [List.sum_toFinset _ higher_nodup]
  have h : higherClasses =
      [(-1,-2),(-1,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),(0,0),(0,1)] := by decide
  rw [h]
  norm_num [massExtra,massDue,gate,show (2:ℤ).toNat = 2 by rfl,
    show (3:ℤ).toNat = 3 by rfl,show (4:ℤ).toNat = 4 by rfl]
  ring

lemma massBlocks_eq (n : ℕ) :
    blockVal x w (massBlocks n) =
      (∑ c ∈ higherClasses.toFinset, massRank n x w c.1 c.2) +
      (∑ c ∈ higherClasses.toFinset, capMass n x w c.1 c.2) + massDue n x w := by
  rw [massBlocks,block_flat x w higher_nodup,← massExtra_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [block_map x w ((ranks_nodup n).filter _)]
  exact massTerms_eq x w n c.1 c.2

end
#print axioms massBlocks_eq
end FormalLayers
