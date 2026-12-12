import FormalOptimum.Pointing

/-! Finite certificates for boundary counts and prescribed pairs via pointed sets. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}


open Research.Modulus.Small

def listGood (n M : ℕ) [NeZero M] (xs : List ℕ) : Bool :=
  let L := xs.map (Nat.cast : ℕ → ZMod M)
  decide (L.Nodup ∧ L.length = n ∧ 0 ∈ L) && Witness.omissions L

def candidates (n M : ℕ) : Finset (Finset (ZMod M)) :=
  ((anchored M (n-1)).map (board M)).toFinset

/-- A strictly decreasing checksum proves that the list of sets has no duplicates.
This test requires no converse claim about the checksum. -/
def key (B : Finset (ZMod M)) : ℕ := ∑ x ∈ B, 2^(M-x.val)

def numbered (n M : ℕ) (c : ℕ) : Prop :=
  let L := (anchored M (n-1)).map (board M)
  L.length = c ∧ (L.map key).IsChain (· > ·)

instance (n M c : ℕ) : Decidable (numbered n M c) := by
  unfold numbered
  infer_instance

def tally (n M : ℕ) [NeZero M] (c : ℕ) : Bool :=
  (anchored M (n-1)).all (listGood n M) &&
    decide (numbered n M c) &&
    (List.range M).all (fun i => (anchored M (n-1)).any (fun xs => i ∈ xs))

variable [NeZero M] {c : ℕ}

private lemma aand {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  rwa [Bool.and_eq_true] at h

lemma list_good {xs : List ℕ} (h : listGood n M xs = true) :
    (board M xs).card = n ∧ Valid (board M xs) ∧ 0 ∈ board M xs := by
  let L := xs.map (Nat.cast : ℕ → ZMod M)
  change (decide (L.Nodup ∧ L.length = n ∧ 0 ∈ L) && Witness.omissions L) = true at h
  obtain ⟨guard,omitted⟩ := aand h
  obtain ⟨distinct,length,zero⟩ := of_decide_eq_true guard
  exact ⟨(List.toFinset_card_of_nodup distinct).trans length,
    Witness.valid_of_omissions L distinct omitted,List.mem_toFinset.mpr zero⟩

lemma candidates_iff (pass : tally n M c = true) (A : Finset (ZMod M)) :
    A ∈ candidates n M ↔ (A.card = n ∧ Valid A ∧ 0 ∈ A) := by
  have good := (aand (aand pass).1).1
  rw [candidates,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨xs,hx,rfl⟩
    exact list_good (List.all_eq_true.mp good xs hx)
  · rintro ⟨card,ok,zero⟩
    obtain ⟨xs,mem,down,_⟩ := anchored_representation ok zero
    rw [card] at mem
    exact ⟨xs,mem,down⟩

lemma tally_count (pass : tally n M c = true) : count n M * n = c*M := by
  have stamped : numbered n M c := of_decide_eq_true (aand (aand pass).1).2
  obtain ⟨len,strict⟩ := stamped
  have num : (candidates n M).card = c := by
    exact (List.toFinset_card_of_nodup (List.Nodup.of_map key
      (List.isChain_iff_pairwise.mp strict).nodup)).trans len
  have be : ↥(candidates n M) ≃ AtZero n M :=
    Equiv.subtypeEquivRight (candidates_iff pass)
  rw [count_pointed,← Nat.card_congr be,Nat.card_eq_fintype_card,Fintype.card_coe,num]

lemma tally_pairs (pass : tally n M c = true) (x y : ZMod M) :
    ∃ B : Finset (ZMod M), B.card = n ∧ Valid B ∧ x ∈ B ∧ y ∈ B := by
  have hits := (aand pass).2
  obtain ⟨xs,mem,has⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp hits _ (List.mem_range.mpr (ZMod.val_lt (x-y))))
  have good := (aand (aand pass).1).1
  obtain ⟨size,ok,zero⟩ := list_good (List.all_eq_true.mp good xs mem)
  have diff : x-y ∈ board M xs :=
    mem_board.mpr ⟨_,of_decide_eq_true has,ZMod.natCast_zmod_val _⟩
  have aff := shifted y (board M xs)
  exact ⟨_,aff.card_eq.symm.trans size,aff.valid ok,mem_image.mpr ⟨_,diff,sub_add_cancel ..⟩,
    mem_image.mpr ⟨_,zero,zero_add _⟩⟩

end
#print axioms tally_count
#print axioms tally_pairs
end FormalOptimum
