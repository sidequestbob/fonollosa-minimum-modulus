import FormalCenters.Rules

/-! Split positions in two inventories can be counted independently, including shared labels. -/
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {T L H : Finset (ZMod M)} {m k j u v w : ℕ}

lemma cap_copies (hx : Capacity A c {x} j) (i : ℕ) :
    Capacity A c (Multiset.replicate i x) (i*j) := by
  induction i with
  | zero => simpa using cap_empty A c
  | succ i ih =>
    rw [Multiset.replicate_succ,Nat.succ_mul,add_comm]
    simpa using hx.add ih

lemma Rule.insufficient (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k S T) (pos : 2 ≤ m) (low : 2*m ≤ 3+k)
    (left : Capacity A 0 (exterior A g\S).val u) (right : Capacity A 0 T.val v)
    (extra : Capacity A 0 (Multiset.replicate (3+k-2*m) g) w) :
    u+v+w ≤ m-2 := by
  by_contra! no
  refine impossible_cap hv ((left.add right).add extra) (j:=m-1) (by omega) (by omega) ?_ ?_
  · rw [Multiset.card_add,Multiset.card_add,Multiset.card_replicate,← card_def,← card_def]
    have := r.size
    have := card_sdiff_add_card_eq_card r.src
    have := h.ext_size
    omega
  · have eq : (exterior A g\S).val.sum + S.val.sum = (exterior A g).val.sum :=
      congrArg Prod.fst (val_complement r.src)
    have add : (3+k-2*m) • g = (3-(2*(m:ℤ)-k)) • g := by
      rw [← natCast_zsmul]
      congr 1
      omega
    rw [Multiset.sum_add,Multiset.sum_add,Multiset.sum_replicate,smul_zero,add_zero,add,
      sub_smul,← r.diff,show (3:ℤ) • g = 3*g by simp [zsmul_eq_mul],← h.ext_sum]
    linear_combination eq

lemma Rule.low_six (h : Anchor A g) (hv : Valid A) (r : Rule A g m k S T)
    (pos : 2 ≤ m) (low : 2*m ≤ 3+k)
    (incl : K ⊆ exterior A g) (out : K ⊆ outputs A 0) :
    (K\S).card + (K∩T).card ≤ m-2 := by
  have p := cap_outputs (sdiff_subset.trans out : K\S ⊆ outputs A 0)
  have q := cap_outputs (inter_subset_left.trans out : K∩T ⊆ outputs A 0)
  have left := p.more (Supported.of_sub (sdiff_subset.trans (ext_sub A g) : exterior A g\S ⊆ A))
    (val_le_iff.mpr (sdiff_subset_sdiff incl (Subset.refl S)))
  have right := q.more (Supported.of_sub (r.dst.trans (ext_sub A g))) (val_le_iff.mpr inter_subset_right)
  have e := cap_copies (cap_single h.one 0) (3+k-2*m)
  simpa using r.insufficient h hv pos low left right e

lemma Rule.low_three (h : Anchor A g) (hv : Valid A) (r : Rule A g m k P Q)
    (pos : 2 ≤ m) (low : 2*m ≤ 3+k) (split : g ∈ outputs A 0)
    (lh : Disjoint L H) (l : L ⊆ exterior A g) (z : H ⊆ exterior A g)
    (ones : L ⊆ outputs A 0) (threes : ∀ x ∈ H, Capacity A 0 {x} 3) :
    (L\P).card + 3*(H\P).card + k + 5 ≤ 3*m := by
  have p := cap_outputs (sdiff_subset.trans ones : L\P ⊆ outputs A 0)
  have q : Capacity A 0 (H\P).val ((H\P).card * 3) := by
    simpa using cap_sum (H\P) (fun _ => 3) (fun x hx => threes x (sdiff_subset hx))
  have sub : (L\P).val + (H\P).val ≤ (exterior A g\P).val := by
    have d := lh.mono (show L\P ⊆ L from sdiff_subset) (show H\P ⊆ H from sdiff_subset)
    change ((L\P).disjUnion (H\P) d).val ≤ _
    apply val_le_iff.mpr
    intro x hx
    rcases mem_disjUnion.mp hx with hx | hx
    · exact sdiff_subset_sdiff l (Subset.refl P) hx
    · exact sdiff_subset_sdiff z (Subset.refl P) hx
  have left := (p.add q).more
    (Supported.of_sub (sdiff_subset.trans (ext_sub A g) : exterior A g\P ⊆ A)) sub
  have right := cap_zero (Supported.of_sub (r.dst.trans (ext_sub A g))) 0
  have e := cap_copies (cap_output split) (3+k-2*m)
  have := r.insufficient h hv pos low left right e
  omega

end
end FormalCenters
