import FormalRows.CellC

/-!
When all type B rows have a singleton negative side, their negative
labels form a set W of the same size. Every other row contains W
positively. At size three the type B positives are the three pairs on W.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι}

structure Oriented (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (n : ι → ℕ) : Prop extends Cell A s P Q n where
  one : ∀ i ∈ marksB s P Q, (Q i).card = 1

def labelsB (s : Finset ι) (P Q : ι → Finset (ZMod N)) : Finset (ZMod N) :=
  (marksB s P Q).biUnion Q

theorem Oriented.two (h : Oriented A s P Q n) (hi : i ∈ marksB s P Q) : (P i).card = 2 := by
  have := h.one i hi
  have := (mem_B.mp hi).2
  omega

theorem Oriented.separate (h : Oriented A s P Q n)
    (hi : i ∈ marksB s P Q) (hj : j ∈ marksB s P Q) (ne : i ≠ j) : Disjoint (Q i) (Q j) :=
  (h.disj j (mem_B.mp hj).1).mono_left (h.cross.forced (mem_B.mp hj).1
    (mem_B.mp hi).1 ne.symm (h.one i hi))

theorem Oriented.card (h : Oriented A s P Q n) : (labelsB s P Q).card = (marksB s P Q).card := by
  have d : ((marksB s P Q) : Set ι).PairwiseDisjoint Q :=
    fun _ hi _ hj ne => h.separate hi hj ne
  rw [labelsB,card_biUnion d,sum_congr rfl h.one]
  simp

theorem Oriented.join (h : Oriented A s P Q n) (hi : i ∈ s) :
    labelsB s P Q ⊆ P i ∪ Q i := by
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  by_cases eq : i = j
  · subst j; exact mem_union_right _ hx
  · exact mem_union_left _ (h.cross.forced hi (mem_B.mp hj).1 eq (h.one j hj) hx)

theorem Oriented.pin (h : Oriented A s P Q n) (hi : i ∈ s) (no : i ∉ marksB s P Q) :
    labelsB s P Q ⊆ P i := by
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  exact h.cross.forced hi (mem_B.mp hj).1 (fun e => no (e.symm ▸ hj)) (h.one j hj) hx

theorem Oriented.count (h : Oriented A s P Q n) : (marksB s P Q).card ≤ 3 := by
  by_cases empty : marksB s P Q = ∅
  · simp [empty]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
  have a := (mem_B.mp hi).1
  have bound := card_le_card (h.join a)
  rwa [h.card,card_union_of_disjoint (h.disj _ a),(mem_B.mp hi).2] at bound

theorem Oriented.full_three (h : Oriented A s P Q n) (three : (marksB s P Q).card = 3)
    (hi : i ∈ marksB s P Q) : labelsB s P Q = P i ∪ Q i := by
  apply eq_of_subset_of_card_le (h.join (mem_B.mp hi).1)
  rw [card_union_of_disjoint (h.disj _ (mem_B.mp hi).1),h.card,three,(mem_B.mp hi).2]

theorem Oriented.no_common (h : Oriented A s P Q n) (three : (marksB s P Q).card = 3)
    {x : ZMod N} (common : ∀ i ∈ marksB s P Q, x ∈ P i) : False := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (marksB s P Q).card by omega)
  have xw : x ∈ labelsB s P Q := by
    rw [h.full_three three hi]
    exact mem_union_left _ (common i hi)
  obtain ⟨j,hj,xj⟩ := mem_biUnion.mp xw
  exact disjoint_left.mp (h.disj j (mem_B.mp hj).1) (common j hj) xj

theorem Oriented.different (h : Oriented A s P Q n) (three : (marksB s P Q).card = 3)
    (hi : i ∈ marksB s P Q) (hj : j ∈ marksB s P Q) (ne : i ≠ j) :
    disp (P i) (Q i) ≠ disp (P j) (Q j) := by
  intro eq
  have whole : (∑ x ∈ P i, x) + (∑ x ∈ Q i, x) = (∑ x ∈ P j, x) + ∑ x ∈ Q j, x := by
    rw [← sum_union (h.disj _ (mem_B.mp hi).1),← sum_union (h.disj _ (mem_B.mp hj).1),
      ← h.full_three three hi,← h.full_three three hj]
  obtain ⟨x,hx⟩ := card_eq_one.mp (h.one _ hi)
  obtain ⟨y,hy⟩ := card_eq_one.mp (h.one _ hj)
  have xi : x ∈ Q i := by simp [hx]
  have yj : y ∈ Q j := by simp [hy]
  simp only [disp,val_sum_id,hx,hy,sum_singleton] at eq whole
  have xy := h.board.double _ (h.neg i (mem_B.mp hi).1 xi) _ (h.neg j (mem_B.mp hj).1 yj)
    (by linear_combination whole - eq)
  exact disjoint_left.mp (h.separate hi hj ne) xi (xy.symm ▸ yj)

theorem Oriented.A_fixed (h : Oriented A s P Q n) (hi : i ∈ marksA s P Q n) :
    labelsB s P Q ⊆ P i := by
  obtain ⟨si,p,q,_⟩ := mem_A.mp hi
  exact h.pin si (by simp [mem_B,p,q])

theorem Oriented.no_A (h : Oriented A s P Q n) (three : (marksB s P Q).card = 3) :
    (marksA s P Q n).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro i hi
  have le := card_le_card (h.A_fixed hi)
  rw [h.card,three,(mem_A.mp hi).2.1] at le
  omega

theorem Oriented.A_le (h : Oriented A s P Q n) (two : (marksB s P Q).card = 2) :
    (marksA s P Q n).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra no
  have eq (k : ι) (hk : k ∈ marksA s P Q n) : labelsB s P Q = P k :=
    eq_of_subset_of_card_le (h.A_fixed hk) (by rw [h.card,two,(mem_A.mp hk).2.1])
  have si := (mem_A.mp hi).1
  have sj := (mem_A.mp hj).1
  obtain ⟨x,hx,hy⟩ := h.cross i si j sj no
  rw [← eq i hi,eq j hj] at hx
  exact disjoint_left.mp (h.disj _ sj) hx hy

end
end Research.Modulus.SignedRows
