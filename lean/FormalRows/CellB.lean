import FormalRows.Orientation

/-!
The local bound in the presence of type B and absence of type C. The two
orientations either agree or determine a closed family of just two rows.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι}

theorem mass_B (hi : i ∈ marksB s P Q) : mass (P i).card (Q i).card = 1/8 := by
  norm_num [mass,(mem_B.mp hi).2]

theorem total_B (s : Finset ι) (P Q : ι → Finset (ZMod N)) :
    total (marksB s P Q) P Q = (marksB s P Q).card / 8 := by
  unfold total
  rw [sum_congr rfl (fun _ hi => mass_B hi),sum_const,nsmul_eq_mul]
  ring

theorem Cell.orientation (h : Cell A s P Q n) :
    Oriented A s P Q n ∨ Oriented A s Q P n ∨
      ((marksB s P Q).card = 2 ∧ (marksA s P Q n).card = 0 ∧ score s P Q = -4) := by
  classical
  by_cases a : ∀ i ∈ marksB s P Q, (Q i).card = 1
  · exact Or.inl ⟨h,a⟩
  by_cases b : ∀ i ∈ marksB s P Q, (P i).card = 1
  · exact Or.inr (Or.inl ⟨h.symm,by rw [marksB_symm]; exact b⟩)
  push Not at a b
  obtain ⟨j,hj,bigj⟩ := a
  obtain ⟨i,hi,bigi⟩ := b
  have pi := (h.B_size hi).2
  have pj := (h.B_size hj).2
  have qi : (Q i).card = 1 := by omega
  have qj : (P j).card = 1 := by omega
  have ne : i ≠ j := by rintro rfl; omega
  have si := (mem_B.mp hi).1
  have sj := (mem_B.mp hj).1
  have all := h.cross.closed h.disj si sj ne qi qj
  have pair : s = {i,j} := by
    apply Subset.antisymm
    · intro k hk
      simpa only [mem_insert,mem_singleton] using all k hk
    · exact insert_subset si (singleton_subset_iff.mpr sj)
  have every : marksB s P Q = s := by
    apply Subset.antisymm (filter_subset _ _)
    intro k hk
    rcases all k hk with rfl | rfl <;> assumption
  have count : (marksB s P Q).card = 2 := by rw [every,pair,card_pair ne]
  refine Or.inr (Or.inr ⟨count,?_,?_⟩)
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨sk,p,q,_⟩ := mem_A.mp hk
    have := (mem_B.mp (show k ∈ marksB s P Q by rw [every]; exact sk)).2
    omega
  · have eq := total_B s P Q
    rw [count,every] at eq
    norm_num [score,eq]

theorem Cell.B_count (h : Cell A s P Q n) : (marksB s P Q).card ≤ 3 := by
  rcases h.orientation with oriented | oriented | ⟨c,_,_⟩
  · exact oriented.count
  · rw [← marksB_symm]; exact oriented.count
  · omega

theorem Oriented.score_B [NeZero N] (h : Oriented A s P Q n) (no : ¬ HasC s P Q)
    (someB : (marksB s P Q).Nonempty) : score s P Q ≤ 2*((marksB s P Q).card : ℚ) - 2 := by
  classical
  let t := s \ marksB s P Q
  have sub : t ⊆ s := sdiff_subset
  have split : total s P Q = total t P Q + (marksB s P Q).card / 8 := by
    rw [← total_B]
    exact (sum_sdiff (show marksB s P Q ⊆ s from filter_subset _ _)).symm
  have pin (k : ι) (hk : k ∈ t) := h.pin (sub hk) (mem_sdiff.mp hk).2
  have big (k : ι) (hk : k ∈ t) : 4 ≤ (P k).card + (Q k).card := by
    obtain ⟨j,hj⟩ := someB
    have sk := sub hk
    have sj := (mem_B.mp hj).1
    have ne : k ≠ j := fun eq => (mem_sdiff.mp hk).2 (eq.symm ▸ hj)
    obtain ⟨x,hx,_⟩ := h.cross k sk j sj ne
    obtain ⟨y,hy,_⟩ := h.cross.symm k sk j sj ne
    have := card_pos.mpr (show (P k).Nonempty from ⟨x,hx⟩)
    have := card_pos.mpr (show (Q k).Nonempty from ⟨y,hy⟩)
    have nb : (P k).card + (Q k).card ≠ 3 := fun e => (mem_sdiff.mp hk).2 (mem_B.mpr ⟨sk,e⟩)
    have nc : ¬ ((P k).card = 1 ∧ (Q k).card = 1) := fun e => no ⟨k,sk,e⟩
    omega
  have c := h.count
  have pos := card_pos.mpr someB
  rcases show (marksB s P Q).card = 1 ∨ (marksB s P Q).card = 2 ∨
      (marksB s P Q).card = 3 by omega with one | two | three
  · have rows := h.toRows.mono sub
    have cross := (h.cross.mono sub).pin_pos rows.disj pin
    have b := cross.support_three (fun k hk => (rows.disj k hk).mono_left sdiff_subset) (by
      intro k hk
      have := big k hk
      rw [card_sdiff_of_subset (pin k hk),h.card,one]
      omega)
    have bt : total t P Q ≤ 3/16 := by
      unfold total at *
      rw [sum_mass_strip pin (Y:=∅) (fun _ _ => empty_subset _),h.card,one]
      simp only [card_empty,sdiff_empty]
      rw [show mass 1 0 = 1/2 by norm_num [mass]]
      linarith
    rw [score,split,one]
    push_cast
    linarith
  · have bt := h.pin_two sub pin (Y:=∅) (fun _ _ => empty_subset _)
      (by rw [h.card,two,card_empty]) big (by
        intro k hk p _
        rw [card_sdiff_of_subset (pin k hk),h.card,two] at p
        have := h.lp k (sub hk)
        omega)
    rw [score,split,two]
    push_cast
    linarith
  · rw [three]
    push_cast
    linarith [h.basic]

theorem Cell.with_B [NeZero N] (h : Cell A s P Q n) (no : ¬ HasC s P Q)
    (someB : (marksB s P Q).Nonempty) :
    score s P Q ≤ 2*((marksB s P Q).card : ℚ) - 2 ∧
    ((marksB s P Q).card = 2 → (marksA s P Q n).card ≤ 1) := by
  rcases h.orientation with a | b | ⟨two,zero,neg⟩
  · exact ⟨a.score_B no someB,a.A_le⟩
  · rw [← score_symm,← marksB_symm,← marksA_symm]
    rw [← marksB_symm] at someB
    exact ⟨b.score_B (by rw [hasC_symm]; exact no) someB,b.A_le⟩
  · norm_num [two,zero,neg]

end
end Research.Modulus.SignedRows
