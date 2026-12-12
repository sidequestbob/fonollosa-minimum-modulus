import FormalLayers.Layers

/-! The finite row and variable index ranges. -/
namespace FormalLayers
open Finset
variable {n s k t r : ℕ}

lemma ranks_iff :
    (t,r) ∈ (ranks n).toFinset ↔ t ≤ 2 ∧ 1 ≤ r ∧ 2*r+2 ≤ n+t := by
  simp only [List.mem_toFinset,ranks,List.mem_flatMap,List.mem_cons,List.not_mem_nil,
    or_false,List.mem_map,Prod.mk.injEq,List.mem_range'_1]
  constructor
  · rintro ⟨t',ht,r',hr,rfl,rfl⟩
    omega
  · rintro ⟨ht,hr,k⟩
    exact ⟨t,by omega,r,by omega,rfl,rfl⟩

lemma ranks_nodup (n : ℕ) : (ranks n).Nodup := by
  rw [ranks,List.nodup_flatMap]
  constructor
  · intro t _
    exact List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) (List.nodup_range' ..)
  · refine List.Pairwise.imp_of_mem ?_ (show ([0,1,2]:List ℕ).Nodup by decide)
    intro t u _ _ hne x hx hx'
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,he⟩ := List.mem_map.mp hx'
    exact hne (Prod.mk.inj he).1.symm

abbrev lengthSet (n : ℕ) := (lengths n).toFinset
abbrev cutSet (n : ℕ) := (cuts n).toFinset
abbrev above (n : ℕ) := (lengthSet n).filter (low n < ·)
abbrev firstHalf (n : ℕ) := (lengthSet n).filter (fun s => s ≤ n-s ∧ n-s ≤ high n)
abbrev cutHalf (n : ℕ) := (cutSet n).filter (fun k => 2*k ≤ n)
abbrev afterCut (n : ℕ) := (cutSet n).filter (low n < ·)
abbrev xSet (n s : ℕ) := (List.range' 1 (n-s+1)).toFinset

lemma low_ge (n : ℕ) : 2 ≤ low n := le_max_left .. 

lemma indices_le (hn : 6 ≤ n) :
    low n < high n ∧ high n ≤ n - low n + 1 ∧ n-low n+1 < n := by
  unfold low high
  split_ifs <;> omega

lemma length_iff : s ∈ lengthSet n ↔ low n ≤ s ∧ s ≤ high n := by
  simp only [lengthSet,lengths,List.mem_toFinset,List.mem_range'_1]
  omega

lemma cut_iff : k ∈ cutSet n ↔ low n ≤ k ∧ k ≤ n-low n := by
  simp only [cutSet,cuts,List.mem_toFinset,List.mem_range'_1]
  have h := low_ge n
  omega

lemma above_iff : s ∈ above n ↔ low n < s ∧ s ≤ high n := by
  rw [above,mem_filter,length_iff]
  omega

lemma cutHalf_iff : k ∈ cutHalf n ↔ low n ≤ k ∧ 2*k ≤ n := by
  rw [cutHalf,mem_filter,cut_iff]
  omega

lemma firstHalf_iff : s ∈ firstHalf n ↔
    low n ≤ s ∧ s ≤ n-s ∧ n-s ≤ high n := by
  rw [firstHalf,mem_filter,length_iff]
  omega

lemma afterCut_iff : k ∈ afterCut n ↔ low n < k ∧ k ≤ n-low n := by
  rw [afterCut,mem_filter,cut_iff]
  omega

lemma xSet_iff : k ∈ xSet n s ↔ 1 ≤ k ∧ k ≤ n-s+1 := by
  simp only [xSet,List.mem_toFinset,List.mem_range'_1]
  omega

lemma length_bounds (hn : 6 ≤ n) (hs : s ∈ lengthSet n) : 2 ≤ s ∧ s ≤ n := by
  rw [length_iff] at hs
  have hh := indices_le hn
  have hl := low_ge n
  omega

lemma cut_bounds (hn : 6 ≤ n) (hk : k ∈ cutSet n) : 2 ≤ k ∧ k ≤ n-2 := by
  rw [cut_iff] at hk
  have hl := low_ge n
  omega

end FormalLayers
