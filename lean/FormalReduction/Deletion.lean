import FormalReduction.Gaps

/-!
Weight transfer through a deletion. These lemmas do not require
that the mask map be injective. They apply both to the exterior
successor permutation and to partial translations on kept masks.
-/

namespace Research.Modulus.Deletion
open Finset

abbrev Cube {X : Type*} (E : Finset X) := ↥E.powerset

variable {X : Type*} [DecidableEq X] {E : Finset X}

omit [DecidableEq X] in
theorem subset (S : Cube E) : S.val ⊆ E := mem_powerset.mp S.prop

def drop (S : Cube E) (i : X) : Cube E :=
  ⟨S.val.erase i,mem_powerset.mpr ((erase_subset _ _).trans (subset S))⟩

def removed (f : Cube E → Cube E) (S : Cube E) := S.val \ (f S).val
def added (f : Cube E → Cube E) (S : Cube E) := (f S).val \ S.val
def p (f : Cube E → Cube E) (S : Cube E) := (removed f S).card
def gain (f : Cube E → Cube E) (S : Cube E) : ℤ :=
  ((f S).val.card : ℤ) - S.val.card

theorem added_card (f : Cube E → Cube E) (S : Cube E) :
    ((added f S).card : ℤ) = p f S + gain f S := by
  have a := card_sdiff_add_card_inter S.val (f S).val
  have b := card_sdiff_add_card_inter (f S).val S.val
  rw [inter_comm] at b
  unfold added p removed gain
  omega

def receivers (f : Cube E → Cube E) (S : Cube E) :=
  (removed f S).image (drop S)

def senders (f : Cube E → Cube E) (active : Finset (Cube E)) (R : Cube E) :=
  active.filter fun S => R ∈ receivers f S

variable {f : Cube E → Cube E} {S T R : Cube E} {i j : X}

theorem drop_inj (S : Cube E) : Set.InjOn (drop S) ↑S.val := by
  intro i hi j hj e
  have eq : S.val.erase i = S.val.erase j := congrArg Subtype.val e
  by_contra ne
  exact notMem_erase i S.val (eq.symm ▸ (mem_erase.mpr ⟨ne,hi⟩))

theorem receivers_card (f : Cube E → Cube E) (S : Cube E) :
    (receivers f S).card = p f S := by
  exact card_image_of_injOn (fun _ hx _ hy =>
    drop_inj S (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1)

/-- The data of a sender over a fixed receiver. The sender
is recovered by inserting its private index. -/
structure Sends (f : Cube E → Cube E) (R S : Cube E) (i : X) : Prop where
  outside : i ∉ R.val
  source : S.val = insert i R.val
  absent : i ∉ (f S).val

theorem Sends.idx (h : Sends f R S i) : i ∈ S.val := by rw [h.source]; simp
theorem Sends.mem (h : Sends f R S i) : i ∈ E := subset S h.idx
theorem Sends.deleted (h : Sends f R S i) : i ∈ removed f S :=
  mem_sdiff.mpr ⟨h.idx,h.absent⟩
theorem Sends.pos (h : Sends f R S i) : 0 < p f S := card_pos.mpr ⟨i,h.deleted⟩
theorem Sends.size (h : Sends f R S i) : S.val.card = R.val.card + 1 := by
  rw [h.source,card_insert_of_notMem h.outside]
theorem Sends.eq (h : Sends f R S i) : S.val.val = i ::ₘ R.val.val := by
  rw [h.source,insert_val_of_notMem h.outside]

theorem Sends.ne (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T) : i ≠ j := by
  rintro rfl
  exact ne (Subtype.ext (h.source.trans h'.source.symm))

theorem Sends.other (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T) :
    j ∉ S.val := by
  rw [h.source]
  simp [h'.outside,Ne.symm (h.ne h' ne)]

theorem sends_iff : R ∈ receivers f S ↔ ∃ i, Sends f R S i := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hi
    exact ⟨i,notMem_erase _ _,(insert_erase hin).symm,hout⟩
  · rintro ⟨i,h⟩
    refine mem_image.mpr ⟨i,h.deleted,Subtype.ext ?_⟩
    change S.val.erase i = R.val
    rw [h.source,erase_insert h.outside]

/-- Every index in a family of siblings is distinct. -/
theorem sibling_indices {D : Finset (Cube E)}
    [Nonempty X] (family : ∀ S ∈ D, R ∈ receivers f S) :
    ∃ index : Cube E → X, (∀ S ∈ D, Sends f R S (index S)) ∧ Set.InjOn index ↑D := by
  classical
  choose! index hi using (fun S h => sends_iff.mp (family S h))
  refine ⟨index,hi,?_⟩
  intro S hs T ht e
  by_contra ne
  exact (hi S hs).ne (hi T ht) ne e

/-- Distinct forced sibling indices bound the number of additions. -/
theorem sibling_bound {D : Finset (Cube E)} {F : Finset (Cube E)}
    (indices : Cube E → X)
    (send : ∀ S ∈ D, Sends f R S (indices S))
    (inj : Set.InjOn indices ↑D) (hs : S ∈ D)
    (part : F ⊆ D) (forces : ∀ T ∈ F, S ≠ T → indices T ∈ (f S).val) :
    (F.card : ℤ) - 1 ≤ p f S + gain f S := by
  have sub : (F.erase S).image indices ⊆ added f S := by
    intro x hx
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨ne,mem⟩ := mem_erase.mp ht
    exact mem_sdiff.mpr ⟨forces T mem ne.symm,
      (send S hs).other (send T (part mem)) ne.symm⟩
  have le := card_le_card sub
  rw [card_image_of_injOn (inj.mono (show (↑(F.erase S) : Set (Cube E)) ⊆ ↑D from
    fun _ h => part (mem_of_mem_erase h)))] at le
  have bound : F.card ≤ (F.erase S).card + 1 := by
    by_cases h : S ∈ F
    · exact (card_erase_add_one h).symm.le
    · rw [erase_eq_of_notMem h]; omega
  rw [← added_card]
  omega

/-- The sum of incoming weights is exactly the total sent. -/
theorem transfer (f : Cube E → Cube E) (D : Finset (Cube E)) (w : Cube E → ℚ)
    (pos : ∀ S ∈ D, 0 < p f S) :
    (∑ R, ∑ S ∈ senders f D R, w S / (p f S : ℚ)) = ∑ S ∈ D, w S := by
  simp only [senders,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S h
  rw [sum_ite_mem,univ_inter,sum_const,receivers_card,nsmul_eq_mul]
  have ne : (p f S : ℚ) ≠ 0 := by exact_mod_cast (pos S h).ne'
  field_simp

end Research.Modulus.Deletion
