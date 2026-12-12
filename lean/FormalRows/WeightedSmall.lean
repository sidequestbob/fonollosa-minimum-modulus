import FormalRows.Weights

/-!
Weighted estimates in the presence of singleton removals, and a uniform
5/8 bound that can be used after removing one position of each sign.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
variable {A : Finset (ZMod N)} {s t C : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N} {i j : ι}

omit [NeZero N] [DecidableEq ι] in
theorem Mixed.small_positions (h : Mixed A s C P Q z z')
    (hi : i ∈ s) (ci : i ∈ C) (one : (P i).card = 1)
    (hj : j ∈ s) (cj : j ∈ C) (two : (P j).card = 1) (ne : i ≠ j) :
    ∃ X Y : Finset (ZMod N), X.card = 2 ∧ Y.card = 2 ∧
      ∀ k ∈ s, k ≠ i → k ≠ j → X ⊆ P k ∧ Y ⊆ Q k := by
  obtain ⟨_,gi,ei⟩ := h.small i hi ci
  obtain ⟨_,gj,ej⟩ := h.small j hj cj
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨y,hy⟩ := card_eq_one.mp two
  have iy := h.cross.symm.singleton hi hj ne hy
  have jx := h.cross.symm.singleton hj hi ne.symm hx
  have xi : x ∈ P i := by simp [hx]
  have yj : y ∈ P j := by simp [hy]
  have xy : x ≠ y := fun e => disjoint_left.mp (h.disj i hi) xi (e.symm ▸ iy)
  obtain ⟨u,yu,ui⟩ := pair_of_member (show (Q i).card = 2 by omega) iy
  obtain ⟨v,xv,vj⟩ := pair_of_member (show (Q j).card = 2 by omega) jx
  have uv : u ≠ v := by
    intro same
    rw [hx,ui] at ei
    rw [hy,vj] at ej
    simp [disp,yu,xv] at ei ej
    rw [same] at ei
    apply xy
    exact h.board.double _ (h.pos _ hi xi) _ (h.pos _ hj yj) (by linear_combination ei - ej)
  refine ⟨{u,v},{x,y},card_pair uv,card_pair xy,?_⟩
  intro k hk ki kj
  have kx := h.cross.symm.singleton hk hi ki hx
  have ky := h.cross.symm.singleton hk hj kj hy
  have ku : u ∈ P k := by
    obtain ⟨a,ak,ai⟩ := h.cross k hk i hi ki
    rw [ui,mem_insert,mem_singleton] at ai
    rcases ai with rfl | rfl
    · exact False.elim (disjoint_left.mp (h.disj k hk) ak ky)
    · exact ak
  have kv : v ∈ P k := by
    obtain ⟨a,ak,aj⟩ := h.cross k hk j hj kj
    rw [vj,mem_insert,mem_singleton] at aj
    rcases aj with rfl | rfl
    · exact False.elim (disjoint_left.mp (h.disj k hk) ak kx)
    · exact ak
  exact ⟨insert_subset ku (singleton_subset_iff.mpr kv),insert_subset kx (singleton_subset_iff.mpr ky)⟩

theorem Mixed.two_small (h : Mixed A s C P Q z z')
    (hi : i ∈ s) (ci : i ∈ C) (one : (P i).card = 1)
    (hj : j ∈ s) (cj : j ∈ C) (two : (P j).card = 1) (ne : i ≠ j) :
    weighted s C P Q ≤ 9/16 := by
  obtain ⟨X,Y,x,y,pin⟩ := h.small_positions hi ci one hj cj two ne
  let t := s \ {i,j}
  have sub : t ⊆ s := sdiff_subset
  have fixed (k : ι) (hk : k ∈ t) : X ⊆ P k ∧ Y ⊆ Q k := by
    have no := (mem_sdiff.mp hk).2
    simp only [mem_insert,mem_singleton,not_or] at no
    exact pin k (sub hk) no.1 no.2
  have hx (k : ι) (hk : k ∈ t) := (fixed k hk).1
  have hy (k : ι) (hk : k ∈ t) := (fixed k hk).2
  have g := h.mono sub
  have rest := weighted_one (C:=C) (g.toRows.pin hx hy).disj (g.cross.pin g.disj hx hy) (by
    intro k hk ck
    have := (g.small k hk ck).2.1
    have := card_le_card (hx k hk)
    rw [card_sdiff_of_subset (hx k hk),card_sdiff_of_subset (hy k hk),x,y]
    omega)
  have bound : weighted t C P Q ≤ 1/16 := by
    rw [weighted_strip C hx hy,x,y,show mass 2 2 = 1/16 by norm_num [mass]]
    linarith
  have split : weighted s C P Q = weighted t C P Q + weighted {i,j} C P Q :=
    (sum_sdiff (show ({i,j} : Finset _) ⊆ s from insert_subset hi (singleton_subset_iff.mpr hj))).symm
  have part : weighted {i,j} C P Q = 1/2 := by
    unfold weighted
    rw [sum_pair ne,(h.small i hi ci).2.1,(h.small j hj cj).2.1,one,two]
    norm_num [coeff,ci,cj,mass]
  rw [split,part]
  linarith

theorem Mixed.after_one (h : Mixed A s C P Q z z')
    (hi : i ∈ s) (one : (P i).card = 1)
    (large : ∀ j ∈ s, j ∈ C → j ≠ i → 2 ≤ (P j).card) :
    weighted (s.erase i) C P Q ≤ 3/8 := by
  have sub := erase_subset i s
  have pin (k : ι) (hk : k ∈ s.erase i) :=
    h.cross.symm.forced (sub hk) hi (mem_erase.mp hk).1 one
  have empty (k : ι) (_ : k ∈ s.erase i) : (∅ : Finset _) ⊆ P k := empty_subset _
  have g := h.mono sub
  have bound : weighted (s.erase i) C (fun k => P k \ ∅) (fun k => Q k \ P i) ≤ 3/4 := by
    apply weighted_bound (g.toRows.pin empty pin).disj (g.cross.pin g.disj empty pin) (by norm_num)
    intro k hk
    have ne := (mem_erase.mp hk).1
    rw [coeff,sdiff_empty,card_sdiff_of_subset (pin k hk),one]
    have gain := g.gain k hk
    by_cases ck : k ∈ C
    · rw [if_pos ck]
      have := large k (sub hk) ck ne
      linarith [ratio_three (show 3 ≤ (P k).card + ((Q k).card - 1) by omega)]
    · rw [if_neg ck,one_mul]
      obtain ⟨x,hx,_⟩ := h.cross k (sub hk) i hi ne
      have := card_pos.mpr (show (P k).Nonempty from ⟨x,hx⟩)
      exact (ratio_one (by omega)).trans (by norm_num)
  rw [weighted_strip C empty pin,card_empty,one,show mass 0 1 = 1/2 by norm_num [mass]]
  linarith

theorem Mixed.coarse (h : Mixed A s C P Q z z') : weighted s C P Q ≤ 5/8 := by
  by_cases small : ∃ i ∈ s, i ∈ C ∧ (P i).card = 1
  · obtain ⟨i,hi,ci,one⟩ := small
    by_cases extra : ∃ j ∈ s, j ∈ C ∧ (P j).card = 1 ∧ j ≠ i
    · obtain ⟨j,hj,cj,two,ne⟩ := extra
      exact (h.two_small hi ci one hj cj two ne.symm).trans (by norm_num)
    have rest := h.after_one hi one (by
      intro j hj cj ne
      have := (h.small j hj cj).1
      by_contra! no
      exact extra ⟨j,hj,cj,by omega,ne⟩)
    have split : weighted s C P Q = 1/4 + weighted (s.erase i) C P Q := by
      unfold weighted
      rw [← add_sum_erase s _ hi,(h.small i hi ci).2.1,one]
      norm_num [coeff,ci,mass]
    linarith
  apply weighted_bound h.disj h.cross (by norm_num)
  intro i hi
  have := h.gain i hi
  rw [coeff]
  by_cases ci : i ∈ C
  · rw [if_pos ci]
    have := (h.small i hi ci).1
    have ne : (P i).card ≠ 1 := fun e => small ⟨i,hi,ci,e⟩
    linarith [ratio_five (show 5 ≤ (P i).card + (Q i).card by omega)]
  · rw [if_neg ci,one_mul]
    exact (ratio_one (by omega)).trans (by norm_num)

end
end Research.Modulus.SignedRows
