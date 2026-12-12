import FormalLayers.Hits

/-! Counting edge ranks and summing the pointwise adjacent-length bounds. -/
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A : Finset G} {a b : G} {n k t r : ℕ}

def edgeChoices (n k t r : ℕ) :=
  if t = 0 ∧ r+1 ≤ k ∧ k+r+1 ≤ n then (n-2*r-2).choose (k-r-1) else 0

lemma edgeChoices_eq (h : (t,r) ∈ (ranks n).toFinset) (k : ℕ) :
    edgeChoices n k t r = restorations n (k+1) t r 0 := by
  obtain ⟨_,_,hh⟩ := ranks_iff.mp h
  unfold edgeChoices restorations
  rw [binom_eq_choose,binom_eq_choose]
  split_ifs with h₁ h₂ h₂
  · obtain ⟨rfl,_,_⟩ := h₁
    simp only [Nat.add_zero,Nat.sub_zero,Nat.choose_zero_right,one_mul]
    rw [show n-2-2*r=n-2*r-2 by omega,show k+1-r-2=k-r-1 by omega]
  · omega
  · rw [Nat.choose_eq_zero_of_lt (by omega : n+t-2-2*r < k+1+t-r-0-2),mul_zero]
  · rfl

lemma hitSum_eq (hv : UniqueSums A) (hd : Doubling A) (hb : b ∈ A) (ha : a ∈ A)
    (hne : a ≠ b) (k : ℕ) (f : ℕ → ℕ) :
    (∑ S ∈ samples A b a k, hitSum A k f b a S) =
      ∑ tr ∈ (ranks A.card).toFinset, (fullAt A b a tr.1 tr.2).card *
        (edgeChoices A.card k tr.1 tr.2 * f tr.2) := by
  have hm : ∀ p ∈ witnesses A b a (k+1) 0, markFirst b p ∈ samples A b a k :=
    fun _ hp => markFirst_mem hv hb ha hne hp
  unfold hitSum hits
  rw [sum_fiberwise_of_maps_to hm,witnesses,sum_sigma]
  calc
    _ = ∑ m ∈ full A b a, (restorations A.card (k+1) (rowType b a m.1 m.2) m.1.card 0 *
        f m.1.card) := by
      exact sum_congr rfl fun m hm => by
        dsimp only
        rw [sum_const,smul_eq_mul,restored_card (mem_full.mp hm) hv hb ha hne]
    _ = _ := by
      refine (fullRank_sum hv hd hb ha hne
        (fun tr => restorations A.card (k+1) tr.1 tr.2 0 * f tr.2)).trans ?_
      exact sum_congr rfl fun tr ht => by rw [edgeChoices_eq ht]

def edgeCount (A : Finset G) (k : ℕ) (f : ℕ → ℕ) :=
  ∑ tr ∈ (ranks A.card).toFinset, fullCount A tr.1 tr.2 * (edgeChoices A.card k tr.1 tr.2 * f tr.2)

lemma edgeCount_eq (hv : UniqueSums A) (hd : Doubling A) (k : ℕ) (f : ℕ → ℕ) :
    cutSum A k (hitSum A k f) = edgeCount A k f := by
  rw [cutSum,edgeCount,← fullCount_sum A (fun tr => edgeChoices A.card k tr.1 tr.2 * f tr.2)]
  refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
  exact hitSum_eq hv hd hb (mem_erase.mp ha).2 (mem_erase.mp ha).1 k f

omit [AddCommGroup G] in
lemma cutSum_add (A : Finset G) (k : ℕ) (f g : G → G → Finset G → ℕ) :
    cutSum A k (fun b a S => f b a S + g b a S) = cutSum A k f + cutSum A k g := by
  simp only [cutSum,sum_add_distrib]

omit [AddCommGroup G] in
lemma cutSum_mul (A : Finset G) (k c : ℕ) (f : G → G → Finset G → ℕ) :
    cutSum A k (fun b a S => c * f b a S) = c * cutSum A k f := by
  simp only [cutSum,mul_sum]

omit [AddCommGroup G] in
lemma cutSum_mono {f g : G → G → Finset G → ℕ}
    (h : ∀ b ∈ A, ∀ a ∈ A.erase b, ∀ S ∈ samples A b a k, f b a S ≤ g b a S) :
    cutSum A k f ≤ cutSum A k g := by
  unfold cutSum
  exact sum_le_sum fun b hb => sum_le_sum fun a ha => sum_le_sum (h b hb a ha)

theorem complement_raw (hv : UniqueSums A) (hd : Doubling A) (hk : 1 ≤ k) (hn : k < A.card) :
    sampleSize A.card k ≤ unusedNum A k + unusedNum A (A.card-k) + edgeCount A k (fun _ => 1) := by
  rw [← total_samples hk hn,← unusedFlag_sum,← unusedFlag_sum,
    ← cutSum_complement hn.le,← edgeCount_eq hv hd,← cutSum_add,← cutSum_add]
  exact cutSum_mono fun b _ a ha _ hs =>
    complement_bound hv (mem_erase.mp ha).2 (mem_erase.mp ha).1 hs

theorem deletion_raw (hv : UniqueSums A) (hd : Doubling A) (hk : 1 ≤ k) (hn : k < A.card) :
    (k-1)*unusedNum A k + edgeCount A k id ≤ (A.card-k)*unusedNum A (k-1) := by
  rw [← deletion_sum hk hn.le,← unusedFlag_sum,← edgeCount_eq hv hd,← cutSum_mul,← cutSum_add]
  exact cutSum_mono fun b hb a ha _ hs =>
    deletion_bound hv hb (mem_erase.mp ha).2 (mem_erase.mp ha).1 hs

end
#print axioms complement_raw
#print axioms deletion_raw
end FormalLayers
