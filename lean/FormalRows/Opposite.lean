import FormalRows.Adjacent

/-!
The second exceptional configuration on five labels, and the resulting
combined mass bound for adjacent assignments.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j : ι}

theorem High.both (h : High A s P Q z) (size : C.card = 5) (a : Adjacent C T U)
    (hi : i ∈ chosen s P Q C T) (hi' : i ∈ chosen s P Q C U)
    (p : (trim C P i).card = 1) (q : (trim C Q i).card = 1) :
    P i ∩ C = T ∧ Q i ∩ C = C \ U := by
  have pos := (mem_chosen.mp hi).2.1
  have neg := (mem_chosen.mp hi').2.negative
  have := card_le_card pos
  have := card_le_card neg
  have := card_sdiff_of_subset a.sub
  have := card_le_card a.sub
  have := a.size
  have := h.big i (chosen_subset hi)
  have := h.bal i (chosen_subset hi)
  have := trim_card C P i
  have := trim_card C Q i
  exact ⟨eq_of_subset_of_card_le pos (by omega),eq_of_subset_of_card_le neg (by omega)⟩

theorem High.survivor (h : High A s P Q z) (size : C.card = 5) (a : Adjacent C T U)
    (hi : i ∈ chosen s P Q C T) (hj : j ∈ chosen s P Q C T) (ne : i ≠ j)
    (p : (trim C P i).card = 1) (q : (trim C Q i).card = 1)
    (r : trim C P j = trim C Q i) (t : trim C Q j = trim C P i)
    (hi' : i ∈ chosen s P Q C U) : localMass s P Q C U ≤ 1/4 := by
  have pj : (trim C P j).card = 1 := by rw [r,q]
  have qj : (trim C Q j).card = 1 := by rw [t,p]
  have stop : j ∉ chosen s P Q C U := by
    intro hj'
    obtain ⟨u,v⟩ := h.both size a hi hi' p q
    obtain ⟨w,x⟩ := h.both size a hj hj' pj qj
    exact ne ((h.rows C T).unique_small h.board hi hj p q pj qj
      (h.same_residual (chosen_subset hi) (chosen_subset hj) (u.trans w.symm) (v.trans x.symm)))
  have unique : chosen s P Q C U = {i} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hi',?_⟩
    intro k hk
    by_contra no
    have jk : j ≠ k := fun eq => stop (eq.symm ▸ hk)
    have sub := h.cross.compare_one a.step hj hk jk pj
    rw [r] at sub
    obtain ⟨x,hx,hy⟩ := h.cross.chosen C U k hk i hi' no
    exact disjoint_left.mp ((h.rows C U).disj k hk) hx (sub hy)
  norm_num [localMass,unique,total,p,q,mass]

theorem High.opposite_neighbor [NeZero N] (h : High A s P Q z)
    (size : C.card = 5) (a : Adjacent C T U)
    (pair : Opposite (chosen s P Q C T) (trim C P) (trim C Q)) :
    localMass s P Q C U ≤ 1/4 := by
  obtain ⟨i,hi,j,hj,ne,p,q,r,t⟩ := pair
  have pj : (trim C P j).card = 1 := by rw [r,q]
  have qj : (trim C Q j).card = 1 := by rw [t,p]
  by_cases si : i ∈ chosen s P Q C U
  · exact h.survivor size a hi hj ne p q r t si
  by_cases sj : j ∈ chosen s P Q C U
  · exact h.survivor size a hj hi ne.symm pj qj t.symm r.symm sj
  let X := trim C P i ∪ trim C P j
  have two : X.card = 2 := by
    unfold X
    rw [r,card_union_of_disjoint ((h.rows C T).disj i hi),p,q]
  have pin (k : ι) (hk : k ∈ chosen s P Q C U) : X ⊆ trim C Q k :=
    union_subset (h.cross.compare_one a.step hi hk (fun eq => si (eq.symm ▸ hk)) p)
      (h.cross.compare_one a.step hj hk (fun eq => sj (eq.symm ▸ hk)) pj)
  have rows := h.rows C U
  have cross := (h.cross.chosen C U).symm.pin_pos (fun k hk => (rows.disj k hk).symm) pin
  have b := cross.le_default (fun k hk => (rows.disj k hk).symm.mono_left sdiff_subset)
  rw [localMass,← total_symm]
  unfold total at *
  rw [sum_mass_strip pin (Y:=∅) (fun _ _ => empty_subset _),two]
  simp only [card_empty,sdiff_empty]
  rw [show mass 2 0 = 1/4 by norm_num [mass]]
  linarith

theorem High.heavy_neighbor [NeZero N] (h : High A s P Q z)
    (size : C.card = 5) (a : Adjacent C T U)
    (heavy : 3/8 < localMass s P Q C T) : localMass s P Q C U ≤ 1/4 := by
  by_cases pair : Opposite (chosen s P Q C T) (trim C P) (trim C Q)
  · exact h.opposite_neighbor size a pair
  by_cases small : ∃ i ∈ chosen s P Q C T, (trim C P i).card + (trim C Q i).card ≤ 1
  · obtain ⟨i,hi,one⟩ := small
    exact h.singleton_neighbor size a hi one
  exact False.elim ((not_le.mpr heavy) ((h.cross.chosen C T).support_two (h.rows C T).disj
    (by intro i hi; by_contra! no; exact small ⟨i,hi,by omega⟩) pair))

theorem High.adjacent [NeZero N] (h : High A s P Q z)
    (size : C.card = 5) (a : Adjacent C T U) :
    localMass s P Q C T + localMass s P Q C U ≤ 3/4 := by
  by_cases lo : 3/8 < localMass s P Q C T
  · linarith [h.heavy_neighbor size a lo,h.half a.lower size.le]
  by_cases hi : 3/8 < localMass s P Q C U
  · rw [← localMass_symm _ _ _ a.sub] at hi
    have other := h.symm.heavy_neighbor size a.rev hi
    rw [localMass_symm _ _ _ a.lower] at other
    linarith [h.half a.sub size.le]
  linarith

end
end Research.Modulus.SignedRows
