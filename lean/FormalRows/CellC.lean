import FormalRows.Cell

/-!
A type C row forces its two reversed exterior labels in every other row.
This also gives the generic two-position stripping bound used for type B.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A X Y : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z : ZMod N}

theorem Crossing.closed {α : Type*} {L R : ι → Finset α} (h : Crossing s L R)
    (hd : ∀ i ∈ s, Disjoint (L i) (R i)) (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (qi : (R i).card = 1) (pj : (L j).card = 1) :
    ∀ k ∈ s, k = i ∨ k = j := by
  have eq := eq_of_subset_of_card_le (h.forced hj hi ne.symm qi) (le_of_eq (pj.trans qi.symm))
  intro k hk
  by_contra! no
  have a := h.forced hk hi no.1 qi
  have b := h.symm.forced hk hj no.2 pj
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (R i).card by omega)
  exact disjoint_left.mp (hd k hk) (a hx) (b (eq ▸ hx))

theorem Rows.pin (h : Rows A s P Q) (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    Rows A s (fun i => P i \ X) (fun i => Q i \ Y) where
  pos i hi := sdiff_subset.trans (h.pos i hi)
  neg i hi := sdiff_subset.trans (h.neg i hi)
  disj i hi := (h.disj i hi).mono sdiff_subset sdiff_subset
  inj i hi j hj p q := h.inj i hi j hj
    (by rw [← sdiff_union_of_subset (hx i hi),← sdiff_union_of_subset (hx j hj),p])
    (by rw [← sdiff_union_of_subset (hy i hi),← sdiff_union_of_subset (hy j hj),q])

theorem Cell.pin_two [NeZero N] (h : Cell A s P Q n)
    (sub : t ⊆ s) (hx : ∀ i ∈ t, X ⊆ P i) (hy : ∀ i ∈ t, Y ⊆ Q i)
    (two : X.card + Y.card = 2)
    (big : ∀ i ∈ t, 4 ≤ (P i).card + (Q i).card)
    (rank : ∀ i ∈ t, (P i \ X).card = 1 → (Q i \ Y).card = 1 → 4 ≤ n i) :
    total t P Q ≤ 3/32 := by
  have pinned := (h.toRows.mono sub).pin hx hy
  have cross := (h.cross.mono sub).pin (fun i hi => h.disj i (sub hi)) hx hy
  obtain ⟨z,f⟩ := h.full
  have disp' (i : ι) (hi : i ∈ t) (p : (P i \ X).card = 1) (q : (Q i \ Y).card = 1) :
      disp (P i \ X) (Q i \ Y) = z - disp X Y := by
    have := rank i hi p q
    have := h.lower i (sub hi)
    rw [card_sdiff_of_subset (hx i hi)] at p
    rw [card_sdiff_of_subset (hy i hi)] at q
    rw [disp_strip (hx i hi) (hy i hi),f _ (sub hi) (by omega)]
  have bound := cross.support_two pinned.disj (by
    intro i hi
    have := big i hi
    rw [card_sdiff_of_subset (hx i hi),card_sdiff_of_subset (hy i hi)]
    omega) (no_opposite_of_unique (by
      intro i hi j hj p q r u
      exact pinned.unique_small h.board hi hj p q r u
        ((disp' i hi p q).trans (disp' j hj r u).symm)))
  unfold total at *
  rw [sum_mass_strip hx hy,show mass X.card Y.card = 1/4 by norm_num [mass,two]]
  linarith

theorem Cell.C_A (h : Cell A s P Q n) (c : HasC s P Q)
    (fixed : Fixed A (marksA s P Q n) P Q z) : (marksA s P Q n).card ≤ 1 := by
  obtain ⟨i,hi,p,q⟩ := c
  have ne (j : ι) (hj : j ∈ marksA s P Q n) : j ≠ i := by
    rintro rfl
    have := (mem_A.mp hj).2.1
    omega
  have x (j : ι) (hj : j ∈ marksA s P Q n) :=
    h.cross.forced (mem_A.mp hj).1 hi (ne j hj) q
  have y (j : ι) (hj : j ∈ marksA s P Q n) :=
    h.cross.symm.forced (mem_A.mp hj).1 hi (ne j hj) p
  apply (fixed.strip x y).singleton_bound h.board
  · intro j hj
    rw [card_sdiff_of_subset (x j hj),(mem_A.mp hj).2.1,q]
  · intro j hj
    rw [card_sdiff_of_subset (y j hj),(mem_A.mp hj).2.2.1,p]

theorem Cell.C_B (h : Cell A s P Q n) (c : HasC s P Q)
    (b : (marksB s P Q).Nonempty) : (marksB s P Q).card = 1 ∧ (marksA s P Q n).card = 0 := by
  obtain ⟨i,hi,p,q⟩ := c
  obtain ⟨j,hj⟩ := b
  obtain ⟨sj,e⟩ := mem_B.mp hj
  have ne : i ≠ j := by rintro rfl; omega
  have only2 : ∀ k ∈ s, k = i ∨ k = j := by
    rcases (h.B_size hj).2 with ⟨_,u⟩ | ⟨u,_⟩
    · exact h.cross.symm.closed (fun k hk => (h.disj k hk).symm) hi sj ne p u
    · exact h.cross.closed h.disj hi sj ne q u
  constructor
  · apply card_eq_one.mpr
    refine ⟨j,eq_singleton_iff_unique_mem.mpr ⟨hj,?_⟩⟩
    intro k hk
    obtain ⟨sk,bk⟩ := mem_B.mp hk
    rcases only2 k sk with rfl | rfl <;> first | rfl | omega
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨sk,pk,qk,_⟩ := mem_A.mp hk
    rcases only2 k sk with rfl | rfl <;> omega

theorem Cell.C_only [NeZero N] (h : Cell A s P Q n) (c : HasC s P Q)
    (a : (marksA s P Q n).card = 0) (b : (marksB s P Q).card = 0) : score s P Q ≤ 2 := by
  classical
  obtain ⟨i,hi,p,q⟩ := c
  have sub := erase_subset i s
  have x (j : ι) (hj : j ∈ s.erase i) := h.cross.forced (sub hj) hi (mem_erase.mp hj).1 q
  have y (j : ι) (hj : j ∈ s.erase i) := h.cross.symm.forced (sub hj) hi (mem_erase.mp hj).1 p
  have four (j : ι) (hj : j ∈ s.erase i) : 4 ≤ n j := by
    have sj := sub hj
    have := h.rank j sj
    have := h.lp j sj
    have := h.lq j sj
    have := card_le_card (x j hj)
    have := card_le_card (y j hj)
    have na : j ∉ marksA s P Q n := by simp [card_eq_zero.mp a]
    have nb : j ∉ marksB s P Q := by simp [card_eq_zero.mp b]
    rw [mem_A] at na
    rw [mem_B] at nb
    simp only [sj,true_and] at na nb
    have nc : ¬ ((P j).card = 1 ∧ (Q j).card = 1) :=
      fun r => (mem_erase.mp hj).1 (h.unique_C sj hi r.1 r.2 p q)
    omega
  have bound := h.pin_two sub x y (by omega)
    (by intro j hj; have := h.lower j (sub hj); have := four j hj; omega)
    (fun j hj _ _ => four j hj)
  unfold score total at *
  rw [← add_sum_erase s _ hi,p,q,show mass 1 1 = 1/4 by norm_num [mass]]
  linarith

end
end Research.Modulus.SignedRows
