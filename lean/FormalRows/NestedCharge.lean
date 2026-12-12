import FormalRows.Nested

/-!
Outer ranks three and four. Charge 1 for a separating candidate and 1/2
for a strictly enclosed image. The uniform estimate leaves just the case
where a candidate is entirely inside the original support.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

def saving (k : ℕ) : ℚ := if k = 3 then 23/56 else 13/30

theorem saving_pos (k : ℕ) : 0 < saving k := by unfold saving; split <;> norm_num

theorem saving_le (k : ℕ) : saving k ≤ 1 := by unfold saving; split <;> norm_num

private theorem outer_interleave {k i j : ℕ} (rank : k = 3 ∨ k = 4) (pos : 1 ≤ i+j) :
    interleave k k i j ≤ 1 - saving k := by
  apply interleave_bound _ _ _ pos
  · exact sub_nonneg.mpr (saving_le _)
  all_goals rcases rank with rfl | rfl <;> norm_num [interleave,saving,Nat.choose]

set_option maxHeartbeats 1500000 in
private theorem inner_interleave {k i j : ℕ} (rank : k = 3 ∨ k = 4) (pos : 1 ≤ i+j)
    (hi : i ≤ 3) (hj : j ≤ 3) :
    interleave k k i j * (1 + nestingRatio k k i j / 2) ≤ 1 - saving k := by
  rcases rank with rfl | rfl <;> interval_cases i <;> interval_cases j <;>
    first | omega | norm_num [interleave,saving,nestingRatio,Nat.choose]

variable {α ι : Type*} [DecidableEq α]

def Internal (P Q : Finset α) (x y : α) (L R : Finset α) : Prop :=
  x ∈ P ∧ y ∈ Q ∧ Fits P Q x y L R ∧
  (L \ (P ∪ Q)).card + (R \ (P ∪ Q)).card = 0

def lost (s : Finset ι) (P Q : ι → Finset α) (i : ι) : ℚ :=
  ∑ x ∈ P i, ∑ y ∈ Q i, ∑ j ∈ s, ind (Internal (P i) (Q i) x y (P j) (Q j))

variable [Fintype α] {P Q L R : Finset α} {x y : α}

private theorem pin_pair (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (he : Disjoint L R) (fit : Fits P Q x y L R)
    {k : ℕ} (pk : P.card = k) (qk : Q.card = k)
    (rank : k = 3 ∨ k = 4) (mark : Prop) (sizes : mark → L.card ≤ 4 ∧ R.card ≤ 4) :
    prob (fun σ => Image σ P Q x y ∧ Sep σ L R) +
      ind mark * prob (fun σ => Image σ P Q x y ∧ Within σ x y L R) / 2 ≤
    prob (fun σ => Image σ P Q x y) *
      ((1-saving k) * cost (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card +
      saving k * ind (Internal P Q x y L R)) := by
  let i := (L \ (P ∪ Q)).card
  let j := (R \ (P ∪ Q)).card
  have sep := prob_image_sep_le hd hx hy he fit.pinL fit.pinR
  have nest := prob_image_within_le hd hx hy he
  rw [pk,qk] at sep nest
  apply le_trans (add_le_add sep
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left nest (ind_nonneg mark))
      (by norm_num : (0:ℚ) ≤ 2)))
  let pr := prob (fun σ => Image σ P Q x y)
  have factor : pr * interleave k k i j * cost i j +
      ind mark * (pr * interleave k k i j * cost i j * nestingRatio k k i j) / 2 =
      pr * (interleave k k i j * (1 + ind mark * nestingRatio k k i j / 2) * cost i j) := by
    ring
  rw [factor]
  apply mul_le_mul_of_nonneg_left _ (prob_nonneg _)
  by_cases zero : i+j=0
  · rw [ind_true (show Internal P Q x y L R from ⟨hx,hy,fit,zero⟩)]
    change interleave k k i j * (1 + ind mark * nestingRatio k k i j / 2) * cost i j ≤
      (1-saving k) * cost i j + saving k * 1
    obtain ⟨zi,zj⟩ := Nat.add_eq_zero_iff.mp zero
    rw [zi,zj]
    rcases rank with rfl | rfl <;> norm_num [interleave,nestingRatio,Nat.choose,cost,saving]
  have pos : 1 ≤ i+j := by omega
  apply le_add_of_le_of_nonneg _ (mul_nonneg (saving_pos _).le (ind_nonneg _))
  apply mul_le_mul_of_nonneg_right _ (cost_pos _ _).le
  by_cases h : mark
  · rw [ind_true h,one_mul]
    have bound {U : Finset α} {a : α} (ha : a ∈ U) (hu : a ∈ P ∪ Q) (l : U.card ≤ 4) :
        (U \ (P ∪ Q)).card ≤ 3 := by
      have sub : U \ (P ∪ Q) ⊆ U.erase a := by
        intro u h
        obtain ⟨i,j⟩ := mem_sdiff.mp h
        exact mem_erase.mpr ⟨fun e => j (e.symm ▸ hu),i⟩
      have c := card_le_card sub
      rw [card_erase_of_mem ha] at c
      omega
    exact inner_interleave rank pos (bound fit.pinL (mem_union_right _ hy) (sizes h).1)
      (bound fit.pinR (mem_union_left _ hx) (sizes h).2)
  · rw [ind_false h,zero_mul,zero_div,add_zero,mul_one]
    exact outer_interleave rank pos

variable {s t : Finset ι} {U V : ι → Finset α}

theorem pinned_deductions (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (sub : t ⊆ s)
    (sizes : ∀ j ∈ t, (U j).card ≤ 4 ∧ (V j).card ≤ 4)
    {i : ι} (hi : i ∈ s) (hx : x ∈ U i) (hy : y ∈ V i)
    {k : ℕ} (pk : (U i).card = k) (qk : (V i).card = k) (rank : k = 3 ∨ k = 4) :
    prob (fun σ => Image σ (U i) (V i) x y ∧ Covered s U V σ) +
      (∑ j ∈ t, prob (fun σ => Image σ (U i) (V i) x y ∧ Within σ x y (U j) (V j))) / 2 ≤
    prob (fun σ => Image σ (U i) (V i) x y) *
      ((1-saving k) + saving k * ∑ j ∈ s, ind (Internal (U i) (V i) x y (U j) (V j))) := by
  classical
  let T := s.filter (fun j => Fits (U i) (V i) x y (U j) (V j))
  let C (j : ι) := prob (fun σ => Image σ (U i) (V i) x y ∧ Sep σ (U j) (V j))
  let D (j : ι) := prob (fun σ => Image σ (U i) (V i) x y ∧ Within σ x y (U j) (V j))
  let B (j : ι) := ind (Internal (U i) (V i) x y (U j) (V j))
  let W := U i ∪ V i
  let ext (j : ι) := cost (U j \ W).card (V j \ W).card
  let pr := prob (fun σ => Image σ (U i) (V i) x y)
  have ts : T ⊆ s := filter_subset _ _
  have fit (j : ι) (hj : j ∈ T) := (mem_filter.mp hj).2
  have hcross := fits_crossing (hd i hi) hx hy (cross.mono ts) fit
  have budget : ∑ j ∈ T, ext j ≤ 1 :=
    bollobas (fun j hj => (hd j (ts hj)).mono sdiff_subset sdiff_subset) hcross
  have cover : prob (fun σ => Image σ (U i) (V i) x y ∧ Covered s U V σ) ≤
      ∑ j ∈ T, C j := by
    apply prob_le_sum
    rintro σ ⟨im,j,hj,sep⟩
    have ne : i ≠ j := by
      intro e
      subst j
      exact lt_asymm im.mid (sep x hx y hy)
    have f := (Gap.mk (hd i hi) hx hy im).fits_sep (hd j hj)
      (cross j hj i hi ne.symm) (cross i hi j hj ne) sep
    exact ⟨j,mem_filter.mpr ⟨hj,f⟩,im,sep⟩
  have nested : (∑ j ∈ t, D j) = ∑ j ∈ T, ind (j ∈ t) * D j := by
    have zero (j : ι) (hj : j ∈ s) (no : j ∉ T) : D j = 0 := by
      unfold D prob
      have impossible (σ : Ranking α) : ¬ (Image σ (U i) (V i) x y ∧ Within σ x y (U j) (V j)) := by
        rintro ⟨im,a,ha,b,hb,m,l,r⟩
        have g := Gap.mk (hd i hi) hx hy im
        have g' := Gap.mk (hd j hj) ha hb m
        have ne : i ≠ j := by
          intro e
          subst j
          have eq := (im.pins m hx hy ha hb (hd i hi)).2
          exact l.ne (congrArg σ eq)
        exact no (mem_filter.mpr ⟨hj,g.fits_nested g' (cross j hj i hi ne.symm)
          (cross i hi j hj ne) l r⟩)
      simpa only [ind_false (impossible _)] using mean_const (Ω:=Ranking α) 0
    have e : T.filter (· ∈ t) ⊆ t := fun _ h => (mem_filter.mp h).2
    rw [← sum_subset e (f:=D) (by
      intro j hj nj
      exact zero j (sub hj) (fun u => nj (mem_filter.mpr ⟨u,hj⟩))),sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases h : j ∈ t <;> simp [h]
  change _ + (∑ j ∈ t, D j)/2 ≤ pr * ((1-saving k)+saving k * ∑ j ∈ s, B j)
  rw [nested]
  apply le_trans (add_le_add_left cover _)
  rw [sum_div,← sum_add_distrib]
  calc
    _ ≤ ∑ j ∈ T, pr * ((1-saving k)*ext j + saving k*B j) := by
      apply sum_le_sum
      intro j hj
      exact pin_pair (hd i hi) hx hy (hd j (ts hj)) (fit j hj) pk qk rank (j ∈ t)
        (fun h => sizes j h)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (prob_nonneg _)
      exact add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr (saving_le _)) budget)
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ts (fun _ _ _ => ind_nonneg _))
          (saving_pos _).le)

end
end Research.Modulus.SignedRows
