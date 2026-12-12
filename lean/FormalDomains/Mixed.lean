import FormalRows.Gain
import FormalRows.Support

/-!
The mixed estimate for arbitrary indexed crossing families. When
two small rows occur it suffices to pin three positions. A second
forced negative label is unnecessary.
-/

namespace FormalDomains
open Finset Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {ι : Type*} {A : Finset (ZMod M)} {s : Finset ι}
    {P Q : ι → Finset (ZMod M)} {v z : ZMod M} {i j k : ι}

def Shape (p q : ℕ) : Prop := (p = q+1 ∧ 1 ≤ q) ∨ p = q+2

def Small (P Q : ι → Finset (ZMod M)) (i : ι) : Prop :=
  (P i).card = 2 ∧ (Q i).card = 1

structure Mixed (A : Finset (ZMod M)) (s : Finset ι)
    (P Q : ι → Finset (ZMod M)) (v z : ZMod M) : Prop extends Rows A s P Q where
  cross : Crossing s P Q
  shape : ∀ i ∈ s, Shape (P i).card (Q i).card
  shifts : ∀ i ∈ s, Small P Q i → disp (P i) (Q i) = v ∨ disp (P i) (Q i) = z

theorem Mixed.negative_ne (h : Mixed A s P Q v z) (hi : i ∈ s) (hj : j ∈ s)
    (ij : i ≠ j) {x y : ZMod M} (qi : Q i = {x}) (qj : Q j = {y}) : x ≠ y := by
  intro e
  have pos := h.cross.singleton hi hj ij qj
  exact disjoint_left.mp (h.disj i hi) pos (by simp [qi,e])

/-- Three small rows force three distinct displacements. -/
theorem Mixed.small_distinct (h : Mixed A s P Q v z) (board : Board A)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (si : Small P Q i) (sj : Small P Q j) (sk : Small P Q k) :
    disp (P i) (Q i) ≠ disp (P j) (Q j) := by
  obtain ⟨x,qi⟩ := card_eq_one.mp si.2
  obtain ⟨y,qj⟩ := card_eq_one.mp sj.2
  obtain ⟨u,qk⟩ := card_eq_one.mp sk.2
  have xy := h.negative_ne hi hj ij qi qj
  have xu := h.negative_ne hi hk ik qi qk
  have yu := h.negative_ne hj hk jk qj qk
  have xi := h.cross.singleton hj hi ij.symm qi
  have yj := h.cross.singleton hi hj ij qj
  have pi : P i = {y,u} := (eq_of_subset_of_card_le
    (insert_subset yj (singleton_subset_iff.mpr (h.cross.singleton hi hk ik qk)))
    (by rw [card_pair yu,si.1])).symm
  have pj : P j = {x,u} := (eq_of_subset_of_card_le
    (insert_subset xi (singleton_subset_iff.mpr (h.cross.singleton hj hk jk qk)))
    (by rw [card_pair xu,sj.1])).symm
  intro e
  rw [pi,pj,qi,qj] at e
  simp [disp,xu,yu] at e
  apply xy
  apply board.double _ (h.pos _ hj xi) _ (h.pos _ hi yj)
  linear_combination -e

theorem Mixed.no_third (h : Mixed A s P Q v z) (board : Board A)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (si : Small P Q i) (sj : Small P Q j) (sk : Small P Q k) : False := by
  have e₁ := h.small_distinct board hi hj hk ij ik jk si sj sk
  have e₂ := h.small_distinct board hi hk hj ik ij jk.symm si sk sj
  have e₃ := h.small_distinct board hj hk hi jk ij.symm ik.symm sj sk si
  have a := h.shifts i hi si
  have b := h.shifts j hj sj
  have c := h.shifts k hk sk
  grind

theorem Mixed.pins (h : Mixed A s P Q v z) (hi : i ∈ s) (hj : j ∈ s)
    (ij : i ≠ j) (si : Small P Q i) (sj : Small P Q j) :
    ∃ X Y : Finset (ZMod M), X.card = 2 ∧ Y.card = 1 ∧
      ∀ k ∈ s, k ≠ i → k ≠ j → X ⊆ P k ∧ Y ⊆ Q k := by
  obtain ⟨x,qi⟩ := card_eq_one.mp si.2
  obtain ⟨y,qj⟩ := card_eq_one.mp sj.2
  have xy := h.negative_ne hi hj ij qi qj
  have yj := h.cross.singleton hi hj ij qj
  obtain ⟨u,hu⟩ := card_eq_one.mp (show ((P i).erase y).card = 1 by
    rw [card_erase_of_mem yj,si.1])
  have pi : P i = {y,u} := by rw [← hu,insert_erase yj]
  refine ⟨{x,y},{u},card_pair xy,card_singleton _,?_⟩
  intro k hk ki kj
  have yp := h.cross.singleton hk hj kj qj
  refine ⟨insert_subset (h.cross.singleton hk hi ki qi) (singleton_subset_iff.mpr yp),
    singleton_subset_iff.mpr ?_⟩
  obtain ⟨a,ha,neg⟩ := h.cross i hi k hk ki.symm
  rw [pi,mem_insert,mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact (disjoint_left.mp (h.disj k hk) yp neg).elim
  · exact neg

theorem mixed_ratio {p q : ℕ} (h : Shape p q) (large : ¬ (p = 2 ∧ q = 1)) :
    ratio p q ≤ 5/16 := by
  unfold Shape at h
  by_cases b : 4 ≤ p+q
  · exact ratio_four_except b (by omega)
  have ep : p = 2 := by omega
  have eq : q = 0 := by omega
  norm_num [ep,eq,ratio,Nat.choose]

theorem Mixed.bound [NeZero M] (h : Mixed A s P Q v z) (board : Board A) :
    total s P Q ≤ 5/16 := by
  classical
  by_cases first : ∃ i ∈ s, Small P Q i
  · obtain ⟨i,hi,si⟩ := first
    have sub := erase_subset i s
    unfold total
    rw [← add_sum_erase s _ hi,si.1,si.2]
    by_cases second : ∃ j ∈ s.erase i, Small P Q j
    · obtain ⟨j,hj,sj⟩ := second
      have ne := (mem_erase.mp hj).1.symm
      obtain ⟨X,Y,x,y,pin⟩ := h.pins hi (sub hj) ne si sj
      have rest := erase_subset j (s.erase i)
      have ss := rest.trans sub
      have pins (k : ι) (hk : k ∈ (s.erase i).erase j) :=
        pin k (ss hk) (mem_erase.mp (rest hk)).1 (mem_erase.mp hk).1
      have hp (k) (hk : k ∈ (s.erase i).erase j) := (pins k hk).1
      have hq (k) (hk : k ∈ (s.erase i).erase j) := (pins k hk).2
      have d (k) (hk : k ∈ (s.erase i).erase j) := h.disj k (ss hk)
      have bound := ((h.cross.mono ss).pin d hp hq).support_one
        (fun k hk => (d k hk).mono sdiff_subset sdiff_subset) (by
          intro k hk
          have no := h.no_third board hi (sub hj) (ss hk) ne
            (mem_erase.mp (rest hk)).1.symm (mem_erase.mp hk).1.symm si sj
          unfold Small at no
          have p := card_le_card (hp k hk)
          have q := card_le_card (hq k hk)
          rw [card_sdiff_of_subset (hp k hk),card_sdiff_of_subset (hq k hk)]
          by_contra! low
          exact no ⟨by omega,by omega⟩)
      rw [← add_sum_erase _ _ hj,sj.1,sj.2,sum_mass_strip hp hq,x,y]
      unfold total at bound
      rw [show mass 2 1 = 1/8 by norm_num [mass]]
      linarith
    have pin (j) (hj : j ∈ s.erase i) :=
      h.cross.forced (sub hj) hi (mem_erase.mp hj).1 si.2
    have d (j) (hj : j ∈ s.erase i) := h.disj j (sub hj)
    have bound := ((h.cross.mono sub).pin_pos d pin).support_three
      (fun j hj => (d j hj).mono_left sdiff_subset) (by
        intro j hj
        have no : ¬ Small P Q j := fun sm => second ⟨j,hj,sm⟩
        have shape := h.shape j (sub hj)
        have pos : 0 < (Q j).card := card_pos.mpr (by
          obtain ⟨x,_,hx⟩ := h.cross i hi j (sub hj) (mem_erase.mp hj).1.symm
          exact ⟨x,hx⟩)
        unfold Small at no
        unfold Shape at shape
        rw [card_sdiff_of_subset (pin j hj),si.2]
        omega)
    rw [sum_mass_strip pin (Y := ∅) (fun _ _ => empty_subset _),si.2,card_empty]
    simp only [sdiff_empty]
    unfold total at bound
    rw [show mass 2 1 = 1/8 by norm_num [mass],show mass 1 0 = 1/2 by norm_num [mass]]
    linarith
  exact mass_bound h.disj h.cross (by norm_num)
    (fun i hi => mixed_ratio (h.shape i hi) (fun small => first ⟨i,hi,small⟩))

end
end FormalDomains

#print axioms FormalDomains.Mixed.bound
