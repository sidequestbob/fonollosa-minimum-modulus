import FormalLayers.Deletion
import FormalLayers.SecondMoments

/-! A restored pair of plain pivots is exactly an edge of the sampled
cut. The first marked subset determines the pair, including its rank. -/
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A S T : Finset G} {a b : G} {k : ℕ} {p q : MaskParts G}

def markFirst (b : G) (p : MaskParts G) := insert b (p.1.1 ∪ p.2)
def markSecond (a : G) (p : MaskParts G) := insert a (p.1.2 ∪ p.2)

lemma plain_witness (hne : a ≠ b) (h : p ∈ witnesses A b a (k+1) 0) :
    b ∉ p.1.1 ∪ p.2 ∧ a ∉ p.1.2 ∪ p.2 := by
  rcases p with ⟨⟨P,Q⟩,C⟩
  obtain ⟨_,_,hp,hq,_,hi⟩ := mem_witnesses.mp h
  have he := (rowType_union b a hne hp hq).trans hi
  simp only [rowType,Nat.add_eq_zero_iff,ite_eq_right_iff,one_ne_zero,imp_false] at he
  exact he

lemma markFirst_stamp (hne : a ≠ b) (h : p ∈ witnesses A b a (k+1) 0) :
    stamp (markFirst b p) b = (toSum b p,k+1) := by
  rw [markFirst,stamp_to_dblStamp (mem_insert_self ..),erase_insert (plain_witness hne h).1]
  exact (witness_masks h).2.2.1

lemma markSecond_stamp (hne : a ≠ b) (h : p ∈ witnesses A b a (k+1) 0) :
    stamp (markSecond a p) a = stamp (markFirst b p) b := by
  rw [markFirst_stamp hne h,markSecond,stamp_to_dblStamp (mem_insert_self ..),
    erase_insert (plain_witness hne h).2]
  exact (witness_masks h).2.2.2.1

lemma markFirst_mem (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b)
    (h : p ∈ witnesses A b a (k+1) 0) : markFirst b p ∈ samples A b a k := by
  obtain ⟨hu,hv',e,f,_⟩ := witness_masks h
  obtain ⟨hb',ha'⟩ := plain_witness hne h
  have hc := card_mask e
  have hout := avoids_plain hv ha hb hv' hu ha' (f.trans e.symm)
  exact mem_samples.mpr ⟨insert_subset hb hu,by
    rw [markFirst,card_insert_of_notMem hb']; omega,mem_insert_self ..,
    by simp only [markFirst,mem_insert,not_or]; exact ⟨hne,hout⟩⟩

lemma markSecond_mem (ha : a ∈ A) (h : p ∈ witnesses A b a (k+1) 0) :
    markSecond a p ⊆ A := insert_subset ha (witness_masks h).2.1

lemma forced_deletions (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b)
    (h : p ∈ witnesses A b a (k+1) 0) :
    p.1.1.card ≤ deletedCount A b a (markFirst b p) := by
  have hS := (mem_samples.mp (markFirst_mem hv hb ha hne h)).1
  have hT := markSecond_mem ha h
  have he := markSecond_stamp hne h
  have h₁ : p.1.1 ⊆ (markFirst b p).erase b := by
    rw [markFirst,erase_insert (plain_witness hne h).1]
    exact subset_union_left
  have h₂ : Disjoint p.1.1 (markSecond a p) := by
    rcases p with ⟨⟨P,Q⟩,C⟩
    obtain ⟨hr,_,hp,_,_,_⟩ := mem_witnesses.mp h
    exact disjoint_insert_right.mpr ⟨hr.out_a hv hb ha, disjoint_union_right.mpr ⟨hr.disj,hp⟩⟩
  calc
    _ = ∑ _u ∈ p.1.1, 1 := by simp
    _ = ∑ u ∈ p.1.1, unusedFlag A b a ((markFirst b p).erase u) := by
      refine sum_congr rfl fun u hu => ?_
      rw [unusedFlag,if_neg (deleted_at_pivot hv hS (mem_erase.mp (h₁ hu)).2 hT
        (disjoint_left.mp h₂ hu) he)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h₁ fun _ _ _ => Nat.zero_le _

def hits (A : Finset G) (b a : G) (k : ℕ) (S : Finset G) :=
  (witnesses A b a (k+1) 0).filter fun p => markFirst b p = S

lemma hit_of_edge (hne : a ≠ b) (hs : S ∈ samples A b a k) (e : edge A S b a) :
    (hits A b a k S).Nonempty := by
  obtain ⟨hS,hc,hb,_⟩ := mem_samples.mp hs
  obtain ⟨_,T,hT,ha,he⟩ := mem_filter.mp e
  let U := S.erase b
  let V := T.erase a
  have hU : U ⊆ A := (erase_subset ..).trans hS
  have hV : V ⊆ A := (erase_subset ..).trans hT
  have eqU : dblStamp b U = ((stamp S b).1,k+1) :=
    (stamp_to_dblStamp hb).symm.trans (stamp_pair b hc)
  have eqV : dblStamp a V = ((stamp S b).1,k+1) :=
    (stamp_to_dblStamp ha).symm.trans (he.trans (stamp_pair b hc))
  have hi : rowType b a U V = 0 := by simp [rowType,U,V]
  refine ⟨splitParts U V,mem_filter.mpr ⟨splitParts_mem hne hU hV eqU eqV hi,?_⟩⟩
  change insert b (U\V ∪ U∩V) = S
  rw [sdiff_union_inter]
  exact insert_erase hb

lemma hit_singleton (hv : UniqueSums A) (hne : a ≠ b)
    (hp : p ∈ hits A b a k S) : hits A b a k S = {p} := by
  ext q
  rw [mem_singleton]
  constructor
  · intro hq
    obtain ⟨hp,ep⟩ := mem_filter.mp hp
    obtain ⟨hq,eq⟩ := mem_filter.mp hq
    apply witness_injective hv hq hp
    have ep' := markFirst_stamp hne hp
    have eq' := markFirst_stamp hne hq
    rw [ep] at ep'
    rw [eq] at eq'
    exact (Prod.mk.inj (eq'.symm.trans ep')).1
  · rintro rfl
    exact hp

def hitSum (A : Finset G) (k : ℕ) (f : ℕ → ℕ) (b a : G) (S : Finset G) :=
  ∑ p ∈ hits A b a k S, f p.1.1.card

lemma complement_bound (hv : UniqueSums A) (ha : a ∈ A) (hne : a ≠ b)
    (hs : S ∈ samples A b a k) :
    1 ≤ unusedFlag A b a S + unusedFlag A a b (A\S) + hitSum A k (fun _ => 1) b a S := by
  obtain ⟨hS,_,hb,ha'⟩ := mem_samples.mp hs
  unfold unusedFlag
  split_ifs with h₁ h₂
  · have h := hit_of_edge hne hs (edge_of_used hv hS hb (mem_sdiff.mpr ⟨ha,ha'⟩) h₁ h₂)
    simpa [hitSum] using card_pos.mpr h
  all_goals omega

lemma deletion_bound (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b)
    (hs : S ∈ samples A b a k) :
    (k-1)*unusedFlag A b a S + hitSum A k id b a S ≤ deletedCount A b a S := by
  by_cases h : (hits A b a k S).Nonempty
  · obtain ⟨p,hp⟩ := h
    rw [hitSum,hit_singleton hv hne hp,sum_singleton,id_eq]
    obtain ⟨hw,rfl⟩ := mem_filter.mp hp
    have hu : Used A a (stamp (markFirst b p) b) := by
      rw [← markSecond_stamp hne hw]
      exact subset_used (markSecond_mem ha hw) (mem_insert_self ..) (mem_insert_self ..)
    rw [unusedFlag,if_pos hu,mul_zero,zero_add]
    exact forced_deletions hv hb ha hne hw
  · obtain ⟨hS,hc,hb',_⟩ := mem_samples.mp hs
    rw [hitSum,not_nonempty_iff_eq_empty.mp h,sum_empty,add_zero]
    exact unused_deletes hS hb' hc

end
#print axioms complement_bound
#print axioms deletion_bound
end FormalLayers
