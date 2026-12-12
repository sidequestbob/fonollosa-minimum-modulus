import FormalReduction.Generators

/-! All outside subset sums are distinct modulo a doubling cycle, at every order. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

open Orbit Deletion
variable {C D S T : Finset (ZMod M)} {g x y z : ZMod M}

lemma core_ok (h : Stable A C) : Stable C C :=
  ⟨valid_restrict h.valid h.sub,Subset.refl _,h.cycle⟩

lemma core_inj (h : Stable A C) : DoubleInj C :=
  card_image_iff.mp (by rw [h.cycle])

lemma kept_equal (h : Stable A C) (sa : S ⊆ A) (ta : T ⊆ A)
    (miss : ¬ C ⊆ S) (miss' : ¬ C ⊆ T) (eq : S.val.sum = T.val.sum) : S = T := by
  let U : Cube A := ⟨S,mem_powerset.mpr sa⟩
  let V : Cube A := ⟨T,mem_powerset.mpr ta⟩
  have same := h.inj (show U ∈ kept A C from mem_kept.mpr miss)
    (show V ∈ kept A C from mem_kept.mpr miss') eq
  exact congrArg Subtype.val same

lemma core_orbit (h : Stable A C) (hg : g ∈ C) :
    (range C.card).image (Orbit.iterate g) = C :=
  ((core_ok h).orbit (core_inj h) hg).2

lemma core_order [NeZero M] (h : Stable A C) (hg : g ∈ C) :
    addOrderOf g + 1 = 2^C.card :=
  (core_ok h).order (core_inj h) hg

lemma core_mem (h : Stable A C) (hg : g ∈ C) (hx : x ∈ C) :
    x ∈ AddSubgroup.zmultiples g := by
  rw [← core_orbit h hg] at hx
  obtain ⟨k,_,rfl⟩ := mem_image.mp hx
  have mem := (AddSubgroup.zmultiples g).nsmul_mem (AddSubgroup.mem_zmultiples g) (2^k)
  simpa [nsmul_eq_mul,Orbit.iterate] using mem

/-- All residues of the subgroup have exactly one representation by a
proper subset of C. The empty subset represents zero. -/
theorem core_full [NeZero M] (h : Stable A C) (hg : g ∈ C)
    (hx : x ∈ AddSubgroup.zmultiples g) :
    ∃ S : Finset (ZMod M), S ⊆ C ∧ ¬ C ⊆ S ∧ S.val.sum = x := by
  let R := C.powerset.erase C
  let H := AddSubgroup.zmultiples g
  have sub (U : ↥R) : U.val ⊆ C := mem_powerset.mp (mem_of_mem_erase U.prop)
  have miss (U : ↥R) : ¬ C ⊆ U.val :=
    fun e => (mem_erase.mp U.prop).1 (Subset.antisymm (sub U) e)
  let f (U : ↥R) : H := ⟨U.val.val.sum, H.multiset_sum_mem _ (fun _ hy =>
    core_mem h hg (sub U hy))⟩
  have inj : Function.Injective f := by
    intro U V eq
    exact Subtype.ext (kept_equal (core_ok h) (sub U) (sub V) (miss U) (miss V)
      (congrArg Subtype.val eq))
  have card : Fintype.card ↥R = Fintype.card H := by
    rw [Fintype.card_coe,show R = C.powerset.erase C from rfl,
      card_erase_of_mem (mem_powerset.mpr (Subset.refl _)),card_powerset,
      Fintype.card_zmultiples,← core_order h hg,Nat.add_sub_cancel]
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩).2
  obtain ⟨U,eq⟩ := onto ⟨x,hx⟩
  exact ⟨_,sub U,miss U,congrArg Subtype.val eq⟩

private lemma sum_splits (F : Finset (ZMod M)) : F.val.sum = ∑ x ∈ F, x := by
  change _ = (F.val.map id).sum
  rw [Multiset.map_id]

/-- Every subset of A outside the cycle has its own coset. -/
theorem outside_distinct [NeZero M] (h : Stable A C) (hg : g ∈ C)
    (ss : S ⊆ A \ C) (ts : T ⊆ A \ C)
    (eq : S.val.sum - T.val.sum ∈ AddSubgroup.zmultiples g) : S = T := by
  obtain ⟨U,uc,miss,total⟩ := core_full h hg eq
  have dis : Disjoint U T :=
    disjoint_left.mpr fun _ hu ht => (mem_sdiff.mp (ts ht)).2 (uc hu)
  have same : S = U ∪ T := by
    refine kept_equal h (ss.trans sdiff_subset) (union_subset (uc.trans h.sub)
      (ts.trans sdiff_subset)) (fun e => (mem_sdiff.mp (ss (e hg))).2 hg) ?_ ?_
    · intro sub
      apply miss
      intro a ha
      exact (mem_union.mp (sub ha)).resolve_right fun ht => (mem_sdiff.mp (ts ht)).2 ha
    · rw [sum_splits,sum_splits,sum_union dis,← sum_splits _,← sum_splits U,← sum_splits T,total]
      abel
  apply Subset.antisymm
  · intro a ha
    have mem : a ∈ U ∪ T := same ▸ ha
    exact (mem_union.mp mem).resolve_left fun hu => (mem_sdiff.mp (ss ha)).2 (uc hu)
  rw [same]
  exact subset_union_right

end
#print axioms core_full
#print axioms outside_distinct
end FormalOptimum
