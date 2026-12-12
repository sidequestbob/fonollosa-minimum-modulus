import FormalRows.Charging

/-! Conditional order probabilities for strictly nested images. -/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {P Q L R : Finset α} {x y a b : α} {σ : Ranking α}

/-- After swapping the inner endpoints the two inner extrema are exterior.
The prescribed outer endpoints remain extrema of their original blocks. -/
def FourPins (σ : Ranking α) (P Q L R : Finset α) (x y a b : α) : Prop :=
  (((Sep σ L R ∧ Extreme false σ L a) ∧ Extreme true σ R b) ∧
     Extreme false σ P x) ∧ Extreme true σ Q y

theorem prob_four_pins (hd : Disjoint L R)
    (hp : P ⊆ L) (hq : Q ⊆ R) (hx : x ∈ P) (hy : y ∈ Q)
    (ha : a ∈ L) (hb : b ∈ R) (na : a ∉ P) (nb : b ∉ Q) :
    prob (fun σ => FourPins σ P Q L R x y a b) =
      cost L.card R.card / ((L.card:ℚ)*R.card) / ((P.card:ℚ)*Q.card) := by
  have p := ((sep_stable (Or.inl hp) (Or.inr (hd.mono_left hp))).and
    (extreme_stable hp na false)).and (extreme_stable_off hb (hd.mono_left hp) true)
  have q := ((sep_stable (Or.inr (hd.symm.mono_left hq)) (Or.inl hq)).and
    (extreme_stable_off ha (hd.symm.mono_left hq) false)).and (extreme_stable hq nb true)
  unfold FourPins
  rw [prob_extremes p q (hd.mono hp hq) hx hy,prob_pinned hd ha hb (Subset.refl _) (Subset.refl _) hd]

theorem Gap.nested_swap (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (left : σ y < σ b) (right : σ a < σ x) :
    FourPins (flipAt a b σ) (block P x y) (block Q y x)
      (block P x y ∪ (L \ (P ∪ Q))) (block Q y x ∪ (R \ (P ∪ Q))) y x a b := by
  have na := h.outside (left.trans k.img.mid) right
  have nb := h.outside left (k.img.mid.trans right)
  have off (u : α) (hu : u ∈ P ∪ Q) : flipAt a b σ u = σ u := by
    have ua : u ≠ a := fun e => na (e ▸ hu)
    have ub : u ≠ b := fun e => nb (e ▸ hu)
    rw [flipAt_apply,Equiv.swap_apply_of_ne_of_ne ua ub]
  have sub : block Q y x ⊆ P ∪ Q := by rw [union_comm]; exact block_subset _ h.pos _
  have ea : Extreme false (flipAt a b σ) (block P x y ∪ (L \ (P ∪ Q))) a := by
    intro u hu
    change flipAt a b σ u ≤ flipAt a b σ a
    rcases mem_union.mp hu with hm | hm
    · rw [off _ (block_subset _ h.neg _ hm),flipAt_apply,Equiv.swap_apply_left]
      exact ((show σ u ≤ σ y from h.img.1.2 u hm).trans_lt left).le
    · have hl := (mem_sdiff.mp hm).1
      by_cases ua : u = a
      · rw [ua]
      have ub : u ≠ b := fun e => disjoint_left.mp k.disj hl (e.symm ▸ k.neg)
      rw [flipAt_apply,flipAt_apply,Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne ua ub]
      exact (k.left hl ua).le
  have eb : Extreme true (flipAt a b σ) (block Q y x ∪ (R \ (P ∪ Q))) b := by
    intro u hu
    change flipAt a b σ b ≤ flipAt a b σ u
    rcases mem_union.mp hu with hm | hm
    · rw [off _ (sub hm),flipAt_apply,Equiv.swap_apply_right]
      exact (right.trans_le (show σ x ≤ σ u from h.img.2 u hm)).le
    · have hr := (mem_sdiff.mp hm).1
      by_cases ub : u = b
      · rw [ub]
      have ua : u ≠ a := fun e => disjoint_right.mp k.disj hr (e.symm ▸ k.pos)
      rw [flipAt_apply,flipAt_apply,Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne ua ub]
      exact (k.right hr ub).le
  have mid : flipAt a b σ a < flipAt a b σ b := by simpa using k.img.mid
  refine ⟨⟨⟨⟨?_,ea⟩,eb⟩,?_⟩,?_⟩
  · intro u hu v hv
    exact lt_of_le_of_lt (ea u hu) (mid.trans_le (eb v hv))
  · intro u hu
    change flipAt a b σ u ≤ flipAt a b σ y
    rw [off _ (block_subset _ h.neg _ hu),off _ (mem_union_right _ h.neg)]
    exact h.img.1.2 u hu
  · intro u hu
    change flipAt a b σ x ≤ flipAt a b σ u
    rw [off _ (mem_union_left _ h.pos),off _ (sub hu)]
    exact h.img.2 u hu

def Within (σ : Ranking α) (x y : α) (L R : Finset α) : Prop :=
  ∃ a ∈ L, ∃ b ∈ R, Image σ L R a b ∧ σ y < σ b ∧ σ a < σ x

def nestingRatio (p q i j : ℕ) : ℚ := ((i:ℚ)*j) / (((p+i:ℕ):ℚ)*(q+j:ℕ))

theorem prob_image_within_le (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (he : Disjoint L R) :
    prob (fun σ => Image σ P Q x y ∧ Within σ x y L R) ≤
      prob (fun σ => Image σ P Q x y) *
      interleave P.card Q.card (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card *
      cost (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card *
      nestingRatio P.card Q.card (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card := by
  let I := L \ (P ∪ Q)
  let J := R \ (P ∪ Q)
  let U := block P x y ∪ I
  let V := block Q y x ∪ J
  let F (e : α × α) (σ : Ranking α) :=
    FourPins (flipAt e.1 e.2 σ) (block P x y) (block Q y x) U V y x e.1 e.2
  have start : prob (fun σ => Image σ P Q x y ∧ Within σ x y L R) ≤
      ∑ e ∈ I ×ˢ J, prob (F e) := by
    apply prob_le_sum
    rintro σ ⟨img,a,ha,b,hb,invert,left,right⟩
    have h := Gap.mk hd hx hy img
    have k := Gap.mk he ha hb invert
    have ai : a ∈ I := mem_sdiff.mpr ⟨ha,h.outside (left.trans invert.mid) right⟩
    have bj : b ∈ J := mem_sdiff.mpr ⟨hb,h.outside left (invert.mid.trans right)⟩
    exact ⟨(a,b),mem_product.mpr ⟨ai,bj⟩,h.nested_swap k left right⟩
  have each (e : α × α) (h : e ∈ I ×ˢ J) :
      prob (F e) = cost U.card V.card / ((U.card:ℚ)*V.card) / ((P.card:ℚ)*Q.card) := by
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have ne1 : e.1 ∉ block P x y := fun hu => (mem_sdiff.mp ha).2 (block_subset _ hy _ hu)
    have ne2 : e.2 ∉ block Q y x := fun hv => (mem_sdiff.mp hb).2 (by
      rw [union_comm]; exact block_subset _ hx _ hv)
    let G (σ : Ranking α) := FourPins σ (block P x y) (block Q y x) U V y x e.1 e.2
    have val := prob_four_pins (show Disjoint U V from merged_disjoint hd hx hy he)
      (show block P x y ⊆ U from subset_union_left) (show block Q y x ⊆ V from subset_union_left)
      (mem_block _ _ _) (mem_block _ _ _) (mem_union_right _ ha) (mem_union_right _ hb) ne1 ne2
    rw [block_card hd hx hy,block_card hd.symm hy hx] at val
    exact (prob_flip e.1 e.2 G).trans val
  have u : U.card = P.card+I.card := merged_card hd hx hy L
  have v : V.card = Q.card+J.card := by
    simpa [V,J,union_comm Q P] using merged_card hd.symm hy hx R
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,card_product,u,v,interleave_cost] at start
  apply start.trans_eq
  rw [prob_image hd hx hy]
  unfold nestingRatio I J
  push_cast
  ring

end
end Research.Modulus.SignedRows
