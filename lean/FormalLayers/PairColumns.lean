import FormalLayers.IncidenceColumns
import FormalLayers.MassColumns
import FormalLayers.LayerCombination

/-! Gathering the sixteen p-columns and the triangle column explicitly. -/
namespace FormalLayers
open Finset
noncomputable section
variable {n : ℕ} (x : Var → ℝ) (w : Row → ℝ)

def domainMass (x : Var → ℝ) :=
  ∑ c ∈ classes.toFinset, if 3 ≤ c.2 then frac x c.1 c.2
    else if c.2=2 then frac x c.1 c.2/3 else 0

def pairDue (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) :=
  let d : ℝ := pairs n
  w .orderThree * (d*(frac x 2 (-2) + frac x 2 0)) -
  w .siblings * (frac x 0 1 + frac x 1 1) +
  w .triangle * (x .tri - singleMatch x 2) +
  w .isolated * (2*x .tri - 3*(unmatched x 4 - singleMatch x 4)) +
  w (.last 2) * (singleMatch x 2 - unmatched x 2 - x .tri) +
  w (.last 3) * (singleMatch x 3 - unmatched x 3) +
  w (.last 4) * (singleMatch x 4 - unmatched x 4) +
  inc4 n w * I4' x + inc5 n w * I5 x + inc6 n w * I6 x +
  gate (n ≤ 7) * (w .small * (3*(unmatched x 4 - singleMatch x 4) -
    2*x .tri + singleMatch x 3)) +
  gate (10 ≤ n ∧ n ≤ 12) *
    (w .pathMax * (d*singleMatch x 4) - w .pathMin * (d*singleMatch x 4)) +
  gate (n=10) * (w .three * (d*unmatched x 2)) -
  gate (n=12) * (w .tail12 * (10*d*singleMatch x 4/N n)) +
  gate (n=7) * (w .tail7x * (21*x .tri/N n) + w .tail7y * (7*x .tri/N n))

lemma pairBase_sum (he : ExchangeProfile n x) :
    (∑ c ∈ classes.toFinset, frac x c.1 c.2 * pairBase w c.1 c.2) =
      w .total + w .domain * domainMass x := by
  calc
    _ = w .total * (∑ c ∈ classes.toFinset, frac x c.1 c.2) +
        w .helpers * ((∑ c ∈ classes.toFinset, (c.2.natAbs:ℝ) * frac x c.1 c.2) -
          2*(∑ c ∈ classes.toFinset, if c.1=0 then frac x c.1 c.2 else 0)) +
        w .domain * domainMass x := by
      simp only [domainMass,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun c _ => ?_
      unfold pairBase domainFactor gate
      split_ifs <;> ring
    _ = _ := by rw [he.helpers,sub_self,mul_zero,add_zero,he.total,mul_one]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
lemma pairOther_sum (n : ℕ) :
    x .tri * evalCol (triTerms n) w +
      (∑ c ∈ classes.toFinset, frac x c.1 c.2 * pairOther n w c.1 c.2) =
        pairDue n x w := by
  rw [triTerms_eq,List.sum_toFinset _ classes_nodup]
  norm_num [classes,pairOther,pairDue,I4',I5,I6,unmatched,singleMatch,gate,
    show (2:ℤ).toNat = 2 by rfl,show (3:ℤ).toNat = 3 by rfl,show (4:ℤ).toNat = 4 by rfl]
  simp only [← gate_mul]
  ring

lemma pairBlocks_eq (he : ExchangeProfile n x) :
    blockVal x w (classes.map fun c => .scalar (.p c.1 c.2) (pairTerms n c.1 c.2)) =
      (w .total + w .domain * domainMass x) +
      (∑ c ∈ higherClasses.toFinset, frac x c.1 c.2 * evalCol (classLimits c.1 c.2) w) +
      (∑ c ∈ classes.toFinset, frac x c.1 c.2 * pairRank w c.1) +
      (∑ c ∈ classes.toFinset, frac x c.1 c.2 * pairOther n w c.1 c.2) := by
  rw [block_map x w classes_nodup,← pairBase_sum x w he,← pairCaps_eq]
  simp only [Block.value,pairTerms_eq,frac,mul_add,sum_add_distrib]

lemma profileIncome_eq (hn : 6 ≤ n) (he : ExchangeProfile n x) :
    profileIncome n x w = rankReceipt n x w +
      (∑ c ∈ higherClasses.toFinset, classCap n x w c.1 c.2) +
      (evalCol (profileConstant n) w + w .total + w .domain * domainMass x +
        pairDue n x w + massDue n x w) := by
  rw [profileIncome,profileBlocks,block_cons,Block.value,block_append,
    pairBlocks_eq x w he,massBlocks_eq,rankReceipt_eq x w hn he,← pairOther_sum]
  simp only [classCap,sum_add_distrib]
  ring

end
#print axioms profileIncome_eq
end FormalLayers
