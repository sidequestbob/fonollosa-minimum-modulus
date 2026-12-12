import FormalRows.Coverage

/-!
The leftmost of at least three active image intervals strictly contains
all the others. In particular its two endpoint labels occur with reversed
signs in every other active row.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {P Q L R : Finset α} {x y a b : α} {σ : Ranking α}

theorem Gap.compare (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (cross : ∃ t ∈ P, t ∈ R) (order : σ y ≤ σ b) :
    x = b ∨ σ a < σ x := by
  obtain ⟨t,ht,hr⟩ := cross
  have eq : t = x := by
    by_contra ne
    exact (h.left ht ne).not_ge (order.trans (k.first_le hr))
  subst t
  exact or_iff_not_imp_left.mpr (fun ne => k.right hr ne)

theorem Gap.left_ne (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (cross : ∃ t ∈ P, t ∈ R) (rev : ∃ t ∈ L, t ∈ Q) :
    σ y ≠ σ b := by
  intro eq
  have i := h.compare k cross eq.le
  have j := k.compare h rev eq.ge
  rcases i with e | e
  · exact h.img.mid.ne (eq.trans (congrArg σ e.symm))
  rcases j with f | f
  · exact k.img.mid.ne (eq.symm.trans (congrArg σ f.symm))
  exact lt_asymm e f

variable {s : Finset ι} {U V : ι → Finset α}

def Nested (σ : Ranking α) (P Q L R : Finset α) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, ∃ a ∈ L, ∃ b ∈ R,
    Image σ P Q x y ∧ Image σ L R a b ∧ σ y < σ b ∧ σ a < σ x

theorem first_gap (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (active : ∀ i ∈ s, Inverted σ (U i) (V i))
    (size : 3 ≤ s.card) :
    ∃ i ∈ s, ∃ x y, Gap σ (U i) (V i) x y ∧
      ∀ j ∈ s, j ≠ i → ∀ u v, Gap σ (U j) (V j) u v → σ y < σ v ∧ σ u < σ x := by
  classical
  let T := univ.filter (fun v => ∃ j ∈ s, ∃ u, Gap σ (U j) (V j) u v)
  have ex (i : ι) (hi : i ∈ s) : ∃ u v, Gap σ (U i) (V i) u v := by
    obtain ⟨u,hu,v,hv,img⟩ := active i hi
    exact ⟨u,v,hd _ hi,hu,hv,img⟩
  have nonempty : T.Nonempty := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    obtain ⟨u,v,g⟩ := ex i hi
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,i,hi,u,g⟩⟩
  obtain ⟨y,hy,hmin⟩ := T.exists_min_image (fun v => σ v) nonempty
  obtain ⟨i,hi,x,h⟩ := (mem_filter.mp hy).2
  have earliest (j : ι) (hj : j ∈ s) (ne : j ≠ i) (u v : α)
      (g : Gap σ (U j) (V j) u v) : σ y < σ v :=
    lt_of_le_of_ne (hmin v (mem_filter.mpr ⟨mem_univ _,j,hj,u,g⟩))
      (h.left_ne g (cross i hi j hj ne.symm) (cross j hj i hi ne))
  refine ⟨i,hi,x,y,h,?_⟩
  intro j hj ne u v k
  have hj' := earliest j hj ne u v k
  refine ⟨hj',?_⟩
  rcases h.compare k (cross i hi j hj ne.symm) hj'.le with touch | inside
  · have card : 0 < ((s.erase i).erase j).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hj⟩), card_erase_of_mem hi]
      omega
    obtain ⟨l,hl⟩ := card_pos.mp card
    obtain ⟨lj,hl⟩ := mem_erase.mp hl
    obtain ⟨li,hl⟩ := mem_erase.mp hl
    obtain ⟨a,b,t⟩ := ex l hl
    have hl' := earliest l hl li a b t
    have ha : σ a < σ x := by
      rcases h.compare t (cross i hi l hl li.symm) hl'.le with e | r
      · exact False.elim ((t.left_ne k (cross l hl j hj lj) (cross j hj l hl lj.symm))
          (congrArg σ (e.symm.trans touch)))
      · exact r
    subst v
    rcases t.compare k (cross l hl j hj lj) (t.img.mid.trans ha).le with e | r
    · exact False.elim (ha.ne (congrArg σ e))
    · exact False.elim (lt_asymm ha (k.img.mid.trans r))
  · exact inside

theorem first_pins (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (active : ∀ i ∈ s, Inverted σ (U i) (V i))
    (size : 3 ≤ s.card) :
    ∃ i ∈ s, ∃ x y, Gap σ (U i) (V i) x y ∧
      ∀ j ∈ s, j ≠ i → y ∈ U j ∧ x ∈ V j ∧ Nested σ (U i) (V i) (U j) (V j) := by
  obtain ⟨i,hi,x,y,g,strict⟩ := first_gap σ hd cross active size
  refine ⟨i,hi,x,y,g,?_⟩
  intro j hj ne
  obtain ⟨a,ha,b,hb,img⟩ := active j hj
  have t := Gap.mk (hd j hj) ha hb img
  obtain ⟨l,r⟩ := strict j hj ne a b t
  have fit := g.fits_nested t (cross j hj i hi ne) (cross i hi j hj ne.symm) l r
  exact ⟨fit.pinL,fit.pinR,x,g.pos,y,g.neg,a,ha,b,hb,g.img,img,l,r⟩

theorem nested_weight (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (active : ∀ i ∈ s, Inverted σ (U i) (V i))
    (w : ι → ℚ) (bounds : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    ∑ i ∈ s, w i ≤ 2 + (∑ i ∈ s, w i * ∑ j ∈ s, ind (Nested σ (U i) (V i) (U j) (V j))) / 2 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let f (i j : ι) := ind (Nested σ (U i) (V i) (U j) (V j))
    have nonneg (i j : ι) : 0 ≤ f i j := ind_nonneg _
    by_cases small : s.card ≤ 2
    · apply le_add_of_le_of_nonneg
      · have val := sum_le_sum (s:=s) (fun i hi => (bounds i hi).2)
        rw [sum_const, nsmul_eq_mul, mul_one] at val
        exact val.trans (by exact_mod_cast small)
      · exact div_nonneg (sum_nonneg fun i hi => mul_nonneg (bounds i hi).1
          (sum_nonneg fun j _ => nonneg i j)) (by norm_num)
    obtain ⟨i,hi,x,y,g,pins⟩ := first_pins σ hd cross active (by omega)
    have sub := erase_subset i s
    have rest := ih _ (erase_ssubset hi) (fun j hj => hd j (sub hj))
      (cross.mono sub) (fun j hj => active j (sub hj)) (fun j hj => bounds j (sub hj))
    have inc : (∑ j ∈ s.erase i, w j * ∑ k ∈ s.erase i, f j k) ≤
        ∑ j ∈ s.erase i, w j * ∑ k ∈ s, f j k := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
        (fun k _ _ => nonneg j k)) (bounds j (sub hj)).1
    have two : 2 ≤ ∑ j ∈ s, f i j := by
      have count : (∑ j ∈ s.erase i, f i j) = (s.erase i).card := by
        have one (j : ι) (hj : j ∈ s.erase i) : f i j = 1 :=
          ind_true (pins j (sub hj) (mem_erase.mp hj).1).2.2
        rw [sum_congr rfl one, sum_const, nsmul_eq_mul, mul_one]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f:=f i) (fun j _ _ => nonneg i j))
      rw [count, card_erase_of_mem hi]
      exact_mod_cast (show 2 ≤ s.card-1 by omega)
    have credit := mul_le_mul_of_nonneg_left two (bounds i hi).1
    change _ ≤ 2 + (∑ j ∈ s, w j * ∑ k ∈ s, f j k) / 2
    rw [← add_sum_erase s w hi, ← add_sum_erase s (fun j => w j * ∑ k ∈ s, f j k) hi]
    change _ ≤ 2 + (∑ j ∈ s.erase i, w j * ∑ k ∈ s.erase i, f j k) / 2 at rest
    linarith

end
end Research.Modulus.SignedRows
