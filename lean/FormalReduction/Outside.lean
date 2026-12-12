import FormalReduction.Closure

/-!
The stable part is a single cycle and has at most one outsider.
The latter must be an involution, and it forces odd cycle length.
-/

namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C D : Finset (ZMod N)}
    {t x : ZMod N}

/-- Every nonempty zero-sum subset must contain the entire cycle. -/
theorem Stable.forces_cycle (h : Stable A C) (sub : D ⊆ A)
    (nonempty : D.Nonempty) (zero : D.val.sum = 0) : C ⊆ D := by
  by_contra miss
  let S : Cube A := ⟨D,mem_powerset.mpr sub⟩
  have kept : S ∈ kept A C := mem_kept.mpr miss
  have same := h.unique kept (w := 0) (by simp) (by simp) (by rw [Multiset.sum_zero]; exact zero.symm)
  obtain ⟨y,hy⟩ := nonempty
  have : y ∈ (0 : Multiset (ZMod N)) := same.symm ▸ (show y ∈ S.val.val from hy)
  simp at this

theorem Stable.no_zero (h : Stable A C) (large : 2 ≤ C.card) : (0 : ZMod N) ∉ A := by
  intro zero
  have e := h.forces_cycle (D := {0}) (singleton_subset_iff.mpr zero)
    (singleton_nonempty _) (by simp)
  have := card_le_card e
  rw [card_singleton] at this
  omega

/-- A nonempty stable subsystem must contain the whole stable part. -/
theorem Stable.forces_stable (h : Stable A C) (inj : DoubleInj A)
    (sub : D ⊆ A) (nonempty : D.Nonempty) (closed : ∀ y ∈ D, y+y ∈ D) :
    C ⊆ D := by
  have cycle : D.image (fun y => y+y) = D := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact closed _ hz
    · rw [card_image_of_injOn (inj.mono (show (↑D : Set (ZMod N)) ⊆ ↑A from
        fun _ hx => sub hx))]
  exact h.forces_cycle sub nonempty (Stable.zero_sum ⟨h.valid,sub,cycle⟩)

/-- An even-length cycle could be replaced by copies of the
involution. -/
theorem Stable.odd (h : Stable A C) (large : 2 ≤ C.card)
    (ht : t ∈ A) (order : t+t = 0) : Odd C.card := by
  by_contra notOdd
  have even := Nat.not_odd_iff_even.mp notOdd
  let w := Multiset.replicate C.card t
  have inside : ∀ y ∈ w, y ∈ A := fun _ hy => (Multiset.eq_of_mem_replicate hy).symm ▸ ht
  have zero : w.sum = 0 := by
    obtain ⟨k,e⟩ := even
    rw [Multiset.sum_replicate,e,add_smul,← smul_add,order,smul_zero]
  have same := subword_eq_of_valid h.valid (val_le_iff.mpr h.sub) inside
    (by simp [w]) (zero.trans h.zero_sum.symm)
  have nd : w.Nodup := same.symm ▸ C.nodup
  have count := Multiset.nodup_iff_count_le_one.mp nd t
  have : C.card ≤ 1 := by simpa [w] using count
  omega

/-- A predecessor of the involution would permit a replacement
of the cycle by pairs of involutions and a final split. -/
theorem Stable.no_predecessor (h : Stable A C) (large : 2 ≤ C.card)
    (ht : t ∈ A) (order : t+t = 0) (hx : x ∈ A) (step : x+x = t) : False := by
  obtain ⟨k,hk⟩ := h.odd large ht order
  let w := x ::ₘ x ::ₘ Multiset.replicate (C.card-2) t
  have inside : ∀ y ∈ w, y ∈ A := by
    intro y hy
    simp only [w,Multiset.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · exact hx
    · exact hx
    · exact (Multiset.eq_of_mem_replicate hy).symm ▸ ht
  have sum : w.sum = C.val.sum := by
    rw [Multiset.sum_cons,Multiset.sum_cons,Multiset.sum_replicate,← add_assoc,step,h.zero_sum,
      add_comm,← succ_nsmul,show C.card-2+1 = k+k by omega,add_smul,← smul_add,order,smul_zero]
  have same := subword_eq_of_valid h.valid (val_le_iff.mpr h.sub) inside
    (by simp only [w,Multiset.card_cons,Multiset.card_replicate,card_val]; omega) sum
  have nd : w.Nodup := same.symm ▸ C.nodup
  simp [w] at nd

/-- With closure, every outside label is the involution. If any
other outsider existed, the non-involution outsiders would form
a nonempty stable set disjoint from the cycle. -/
theorem Stable.outsider (h : Stable A C) (large : 2 ≤ C.card)
    (inj : DoubleInj A) (closed : ∀ y ∈ A, y+y ∈ A ∨ y+y = 0)
    (hx : x ∈ A) (out : x ∉ C) : x+x = 0 := by
  by_contra nz
  let D := (A \ C).filter (fun z => z+z ≠ 0)
  have sub : D ⊆ A := (filter_subset _ _).trans sdiff_subset
  have mem : x ∈ D := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,out⟩,nz⟩
  have more : ∀ y ∈ D, y+y ∈ D := by
    intro y hy
    obtain ⟨diff,nonzero⟩ := mem_filter.mp hy
    obtain ⟨inA,no⟩ := mem_sdiff.mp diff
    have step := (closed y inA).resolve_right nonzero
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨step,?_⟩,?_⟩
    · intro yes
      obtain ⟨z,hz,eq⟩ := mem_image.mp (show y+y ∈ C.image (fun z => z+z) by rwa [h.cycle])
      exact no ((inj (h.sub hz) inA eq) ▸ hz)
    · exact fun order => h.no_predecessor large step order inA rfl
  have covers := h.forces_stable inj sub ⟨x,mem⟩ more
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < C.card)
  exact (mem_sdiff.mp (mem_filter.mp (covers hy)).1).2 hy

theorem Stable.shape (h : Stable A C) (large : 2 ≤ C.card)
    (inj : DoubleInj A) (closed : ∀ y ∈ A, y+y ∈ A ∨ y+y = 0) :
    A = C ∨ ∃ t : ZMod N, t ∉ C ∧ t ≠ 0 ∧ t+t = 0 ∧ A = insert t C ∧ Odd C.card := by
  by_cases sub : A ⊆ C
  · exact Or.inl (Subset.antisymm sub h.sub)
  obtain ⟨t,ht,out⟩ := not_subset.mp sub
  have order := h.outsider large inj closed ht out
  have nz : t ≠ 0 := fun e => h.no_zero large (e ▸ ht)
  refine Or.inr ⟨t,out,nz,order,Subset.antisymm ?_ (insert_subset ht h.sub),h.odd large ht order⟩
  intro y hy
  by_cases inside : y ∈ C
  · exact mem_insert_of_mem inside
  have eq := inj hy ht ((h.outsider large inj closed hy inside).trans order.symm)
  exact mem_insert.mpr (Or.inl eq)

end Research.Modulus.Orbit
