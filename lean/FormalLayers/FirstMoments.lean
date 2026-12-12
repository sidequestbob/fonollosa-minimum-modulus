import FormalLayers.Pivots

/-! First pivot moments and the size-biased vacancy count L4, all in
unnormalized form. -/
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A U V S : Finset G} {a b z : G} {s k h : ℕ}

omit [Fintype G] [DecidableEq G] in
lemma stamp_pair (b : G) (hS : S.card = k) :
    stamp S b = ((stamp S b).1,k+1) :=
  Prod.ext rfl (congrArg (· + 1) hS)

omit [Fintype G] [DecidableEq G] in
lemma double_pair (b : G) (hS : S.card = h) :
    dblStamp b S = ((dblStamp b S).1,h+2) :=
  Prod.ext rfl (congrArg (· + 2) hS)

lemma stamp_repeated (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S)
    (e : stamp S b = (z,s)) : z ∈ repeated A s := by
  refine repeated_of_mask hv (hs hb) ((erase_subset b S).trans hs) ?_
  rw [← stamp_to_dblStamp hb,e]

theorem plain_weighted (hv : UniqueSums A) (k : ℕ) (f : G → ℕ) :
    (∑ S ∈ A.powersetCard k, ∑ b ∈ S, f (stamp S b).1) =
      ∑ z ∈ repeated A (k+1), (plain A (k+1) z).card * f z := by
  calc
    _ = ∑ m ∈ (A.powersetCard k).sigma (fun S => S), f (stamp m.1 m.2).1 := by
      rw [sum_sigma]
    _ = ∑ p ∈ (repeated A (k+1)).sigma (fun z => plain A (k+1) z), f p.1 := by
      refine sum_bij (fun m _ => ⟨(stamp m.1 m.2).1,m.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨S,b⟩ hm
        obtain ⟨hs,hb⟩ := mem_sigma.mp hm
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
        exact mem_sigma.mpr ⟨stamp_repeated hv hs hb (stamp_pair b hc),
          mem_filter.mpr ⟨hs hb,S,hs,hb,stamp_pair b hc⟩⟩
      · rintro ⟨S,b⟩ hm ⟨T,a⟩ hn he
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_sigma.mp hm).1
        obtain ⟨ht,hd⟩ := mem_powersetCard.mp (mem_sigma.mp hn).1
        have hba : b = a := congrArg (fun p : Σ _ : G, G => p.2) he
        subst a
        have heq : stamp S b = stamp T b := by
          rw [stamp_pair b hc,stamp_pair b hd]
          exact Prod.ext (congrArg Sigma.fst he) rfl
        have hst := same_subset hv hs ht (add_right_cancel heq)
        change S = T at hst
        subst T
        rfl
      · rintro ⟨z,b⟩ hz
        obtain ⟨_,S,hs,hb,e⟩ := mem_filter.mp (mem_sigma.mp hz).2
        have hc : S.card+1 = k+1 := congrArg Prod.snd e
        refine ⟨⟨S,b⟩,mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hs,Nat.add_right_cancel hc⟩,hb⟩,?_⟩
        change Sigma.mk (β := fun _ : G => G) (stamp S b).1 b = ⟨z,b⟩
        rw [e]
    _ = _ := by
      rw [sum_sigma]
      simp only [sum_const,smul_eq_mul]

theorem first_plain (hv : UniqueSums A) (h : ℕ) (hn : 0 < A.card) :
    (∑ z ∈ repeated A (h+2), (plain A (h+2) z).card) =
      A.card * (A.card-1).choose h := by
  have hh := plain_weighted hv (h+1) (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at hh
  rw [← hh]
  calc
    _ = ∑ _S ∈ A.powersetCard (h+1), (h+1) :=
      sum_congr rfl fun _ hs => (mem_powersetCard.mp hs).2
    _ = _ := by
      rw [sum_const,smul_eq_mul,card_powersetCard]
      have he := Nat.add_one_mul_choose_eq (A.card-1) h
      rw [Nat.sub_add_cancel hn] at he
      exact he.symm

theorem first_all (hv : UniqueSums A) (h : ℕ) :
    (∑ z ∈ repeated A (h+2), (labels A (h+2) z).card) =
      A.card * A.card.choose h := by
  calc
    _ = ((repeated A (h+2)).sigma (fun z => labels A (h+2) z)).card := by rw [card_sigma]
    _ = (A ×ˢ A.powersetCard h).card := by
      symm
      refine card_bij (fun m _ => ⟨(dblStamp m.1 m.2).1,m.1⟩) ?_ ?_ ?_
      · rintro ⟨b,U⟩ hm
        obtain ⟨hb,hu⟩ := mem_product.mp hm
        obtain ⟨hu,hc⟩ := mem_powersetCard.mp hu
        exact mem_sigma.mpr ⟨repeated_of_mask hv hb hu (double_pair b hc),
          labels_iff.mpr ⟨hb,U,hu,double_pair b hc⟩⟩
      · rintro ⟨b,U⟩ hm ⟨a,V⟩ hn he
        obtain ⟨hu,hc⟩ := mem_powersetCard.mp (mem_product.mp hm).2
        obtain ⟨hv',hd⟩ := mem_powersetCard.mp (mem_product.mp hn).2
        have hba : b = a := congrArg (fun p : Σ _ : G, G => p.2) he
        subst a
        have heq : dblStamp b U = dblStamp b V := by
          rw [double_pair b hc,double_pair b hd]
          exact Prod.ext (congrArg Sigma.fst he) rfl
        exact Prod.ext rfl (unique_mask hv hu hv' heq)
      · rintro ⟨z,b⟩ hz
        obtain ⟨hb,U,hu,e⟩ := labels_iff.mp (mem_sigma.mp hz).2
        have hc := Nat.add_right_cancel (card_mask e)
        refine ⟨(b,U),mem_product.mpr ⟨hb,mem_powersetCard.mpr ⟨hu,hc⟩⟩,?_⟩
        change Sigma.mk (β := fun _ : G => G) (dblStamp b U).1 b = ⟨z,b⟩
        rw [e]
    _ = _ := by rw [card_product,card_powersetCard]

def tripleCount (n h : ℕ) := if h = 0 then 0 else n*(n-1).choose (h-1)

theorem first_triple (hv : UniqueSums A) (h : ℕ) (hn : 0 < A.card) :
    (∑ z ∈ repeated A (h+2), (triple A (h+2) z).card) = tripleCount A.card h := by
  have hh := first_all hv h
  simp only [labels_card hv, sum_add_distrib, first_plain hv h hn] at hh
  unfold tripleCount
  split
  · rename_i h0
    subst h
    simp only [Nat.choose_zero_right,mul_one] at hh
    omega
  · rename_i h0
    rw [Nat.choose_eq_choose_pred_add hn (Nat.pos_of_ne_zero h0),mul_add,add_comm
      (A.card * (A.card-1).choose (h-1))] at hh
    exact Nat.add_left_cancel hh

theorem unusedNum_eq (hv : UniqueSums A) (k : ℕ) :
    unusedNum A k = ∑ z ∈ repeated A (k+1),
      (plain A (k+1) z).card * (unused A (k+1) z).card :=
  plain_weighted hv k (fun z => (unused A (k+1) z).card)

end
#print axioms first_plain
#print axioms first_triple
#print axioms unusedNum_eq
end FormalLayers
