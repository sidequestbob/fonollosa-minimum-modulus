import FormalExchange.Children

/-! Only an order-six parent can give two contributing children. -/
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable {p q : Pair M} {x y : ZMod M}

lemma Kin.other_proper (board : Board A) (h : Kin A p q) (m : matched A q.1 q.2)
    (k : ProperRow A p.1 p.2 {v} {q.2}) : ProperRow A q.1 q.2 {v} {p.2} := by
  obtain ⟨x,g⟩ := h.symm.get_match board.valid m
  have hh := h.other_match k
  have e := board.singleton_unique hh.pos hh.neg g.pos.sub g.neg.sub hh.disj g.disj
    (card_singleton _) (card_singleton _) (card_singleton _) (card_singleton _) (by
      have h' := (full_fixed A q.1 q.2).shift ({v},{p.2}) (mem_full.mpr hh)
      have g' := (full_fixed A q.1 q.2).shift ({x},{p.2}) (mem_full.mpr (proper_full g))
      exact h'.trans g'.symm)
  obtain rfl := singleton_inj.mp e.1
  exact g

lemma extra_letter (hv : Research.Modulus.Valid A) (m : ProperRow A b a {v} {u})
    (helper : u ∈ helpers A b a) (hit : (rankRows A b a 2).Nonempty) :
    ∃ x ∈ A, x ≠ u ∧ x ≠ v ∧ x ≠ a ∧ u+u+x = v+v+a := by
  obtain ⟨i,hi⟩ := hit
  obtain ⟨hi,hsize⟩ := mem_filter.mp hi
  have g := (mem_higher.mp hi).1
  obtain ⟨vq,up⟩ := singleton_reversed hv (proper_full m) hi
  have aq : a ∈ i.2 := by
    by_contra miss
    exact disjoint_left.mp g.disj up (full_forces hv g miss helper)
  have va := (single_data m).2.2.2.1
  have Q : i.2 = {v,a} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset vq (singleton_subset_iff.mpr aq))
    rw [← g.balanced,hsize]
    simp [va]
  have hes : (i.1.erase u).card = 1 := by rw [card_erase_of_mem up,hsize]
  obtain ⟨x,hx⟩ := card_eq_one.mp hes
  have hx' : x ∈ i.1.erase u := by rw [hx]; simp
  obtain ⟨xu,xp⟩ := mem_erase.mp hx'
  have xv : x ≠ v := fun e => disjoint_left.mp g.disj xp (e.symm ▸ vq)
  have xa : x ≠ a := fun e => disjoint_left.mp g.disj xp (e.symm ▸ aq)
  have P : i.1 = {u,x} := by rw [← hx,insert_erase up]
  refine ⟨x,g.pos xp,xu,xv,xa,?_⟩
  have eq := g.eq
  rw [P,Q,val_sum_id,val_sum_id, sum_pair (Ne.symm xu),sum_pair va] at eq
  linear_combination eq - single_eq m

lemma extras_equal (hv : Research.Modulus.Valid A) (ha : a ∈ A) (hu : u ∈ A) (hv' : v ∈ A)
    (ua : u ≠ a) (hx : x ∈ A) (xu : x ≠ u) (xa : x ≠ a) (ex : u+u+x = v+v+a)
    (hy : y ∈ A) (ya : y ≠ a) (yu : y ≠ u) (ey : a+a+y = v+v+u) :
    x = y := by
  by_contra xy
  have emp : Supported A 0 := by intro _ h; simp at h
  refine impossible_twice hv hv' ((((emp.cons ha).cons hu).cons hy).cons hx)
    ?_ ((emp.cons hv').cons hv') ?_ ?_
  · simp [xy,xu,xa,yu,ya,ua]
  · simp
  · simp only [Multiset.sum_cons, Multiset.sum_zero]
    linear_combination ex + ey

lemma parent_two (board : Board A) (h : Kin A p q) :
    2*(p.1-q.1) ≠ 0 := by
  intro z
  exact (mem_erase.mp h.input).1 (board.double _ (mem_ordered.mp h.right).1 _
    (mem_ordered.mp h.left).1 (by linear_combination -z))

lemma parent_three (board : Board A) (h : Kin A p q) :
    3*(p.1-q.1) ≠ 0 := by
  intro z
  have hb := (mem_ordered.mp h.left).1
  have hc := (mem_ordered.mp h.right).1
  have ne := (mem_erase.mp h.input).1
  have g : FullRow A p.1 q.1 {p.1} {q.1} := by
    refine ⟨singleton_subset_iff.mpr hb,singleton_subset_iff.mpr hc,by simp [Ne.symm ne],
      dblStamp_iff.mpr ⟨by simp,?_⟩⟩
    simp only [singleton_val,Multiset.sum_singleton]
    linear_combination z
  have e := single_type_match board hb hc g (card_singleton _)
  have f := matchType_zero.mpr (show matched A p.1 q.1 from ⟨_,_,h.parent⟩)
  simp [rowType,f] at e

theorem sibling_order (board : Board A) (hp : p ∈ contributing A) (hq : q ∈ contributing A)
    (h : Kin A p q) : 6*(p.1-q.1) = 0 := by
  obtain ⟨_,m,_,hit,_⟩ := contributing_iff.mp hp
  obtain ⟨_,m',_,hit',_⟩ := contributing_iff.mp hq
  obtain ⟨v,k⟩ := h.get_match board.valid m
  have k' := h.other_proper board m' k
  obtain ⟨x,hx,xu,_,xa,ex⟩ := extra_letter board.valid k h.helper hit
  obtain ⟨y,hy,ya,_,yu,ey⟩ := extra_letter board.valid k' h.symm.helper hit'
  obtain ⟨hu,ha,_,_,_,_,ua⟩ := single_data h.parent
  obtain rfl := extras_equal board.valid ha hu (single_data k).1 ua hx xu xa ex hy ya yu ey
  linear_combination 3 * single_eq h.parent - ex + ey

lemma Kin.same_parent (board : Board A) {r s : Pair M}
    (h : Kin A p q) (g : Kin A r s) (one : p.1 = r.1) (two : q.1 = s.1) :
    p = r ∧ q = s := by
  have f := h.parent
  rw [one,two] at f
  obtain ⟨x,y⟩ := single_unique board f g.parent
  exact ⟨Prod.ext one y,Prod.ext two x⟩

lemma sibling_once [NeZero M] (board : Board A) {r s : Pair M}
    (hp : p ∈ contributing A) (hq : q ∈ contributing A) (h : Kin A p q)
    (hr : r ∈ contributing A) (hs : s ∈ contributing A) (g : Kin A r s) :
    p = r ∨ p = s := by
  have diff := six_pm (parent_two board h) (parent_two board g) (parent_three board h)
    (parent_three board g) (sibling_order board hp hq h) (sibling_order board hr hs g)
  have pA : (p.1,q.1) ∈ ordered A := mem_ordered.mpr ⟨(mem_ordered.mp h.left).1,h.input⟩
  have rA : (r.1,s.1) ∈ ordered A := mem_ordered.mpr ⟨(mem_ordered.mp g.left).1,g.input⟩
  rcases diff_pm board pA rA diff with e|e
  · have one := congrArg Prod.fst e
    have two := congrArg Prod.snd e
    exact .inl (h.same_parent board g one two).1
  · have one := congrArg Prod.fst e
    have two := congrArg Prod.snd e
    exact .inr (h.same_parent board g.symm one two).1

end
#print axioms sibling_once
end FormalExchange
