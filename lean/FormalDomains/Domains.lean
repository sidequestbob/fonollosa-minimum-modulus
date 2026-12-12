import FormalDomains.Packing

/-! The two incidence assertions for domains in the original coordinates. -/

namespace FormalDomains
open Finset FormalExchange FormalCenters
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {c d b : ZMod M}

theorem four_impossible {p q r s : ZMod M}
    (a : Active A p) (e : Active A q) (f : Active A r) (g : Active A s)
    (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s)
    (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s)
    (short : M < 2^A.card) : False := by
  have ab := (show Pair A p q from ⟨a,e,pq⟩).direct_bound
  have ac := (show Pair A p r from ⟨a,f,pr⟩).direct_bound
  have ad := (show Pair A p s from ⟨a,g,ps⟩).direct_bound
  have bc := (show Pair A q r from ⟨e,f,qr⟩).direct_bound
  have bd := (show Pair A q s from ⟨e,g,qs⟩).direct_bound
  have cd := (show Pair A r s from ⟨f,g,rs⟩).direct_bound
  have cap := (density_mono A (union_subset (union_subset a.exterior_H e.exterior_H)
    (union_subset f.exterior_H g.exterior_H))).trans_lt (exterior_small a.board.valid a.zero short)
  have pay : (H A p ∪ H A q) ∩ (H A r ∪ H A s) ⊆
      (J A p r ∪ J A p s) ∪ (J A q r ∪ J A q s) := by
    rw [union_inter_distrib_right,inter_union_distrib_left,inter_union_distrib_left]
    exact Subset.refl _
  have estimate := density_cover A pay
  unfold J at *
  linarith [density_union A (H A p) (H A q),density_union A (H A r) (H A s),
    density_union A (H A p ∪ H A q) (H A r ∪ H A s),a.three,e.three,f.three,g.three]

omit [NeZero M] in
theorem shifted_active (board : Board A) (mem : b ∈ domain A c) (big : 3 ≤ (domain A c).card) :
    Active (shift A b) (b-c) := by
  refine ⟨shift_board board _,?_,?_⟩
  · rw [neg_sub,shift_domain,mem_shift,zero_add]; exact mem
  · rw [neg_sub,shift_domain,shift_size]; exact big

theorem incidence_three (board : Board A) (short : M < 2^A.card) (b : ZMod M) :
    (univ.filter (fun c => b ∈ domain A c ∧ 3 ≤ (domain A c).card)).card ≤ 3 := by
  by_contra! h
  obtain ⟨p,q,r,s,hp,hq,hr,hs,pq,pr,ps,qr,qs,rs⟩ := three_lt_card_iff.mp h
  have a := shifted_active board (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
  have e := shifted_active board (mem_filter.mp hq).2.1 (mem_filter.mp hq).2.2
  have f := shifted_active board (mem_filter.mp hr).2.1 (mem_filter.mp hr).2.2
  have g := shifted_active board (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2
  exact four_impossible a e f g (mt sub_right_inj.mp pq) (mt sub_right_inj.mp pr)
    (mt sub_right_inj.mp ps) (mt sub_right_inj.mp qr) (mt sub_right_inj.mp qs)
    (mt sub_right_inj.mp rs) (by rwa [shift_size])

theorem disjoint_domains (board : Board A) (short : M < 2^A.card)
    (hne : c ≠ d) (hc : 4 ≤ (domain A c).card) (hd : 3 ≤ (domain A d).card) :
    Disjoint (domain A c) (domain A d) := by
  apply disjoint_left.mpr
  intro b bc bd
  have a := shifted_active board bc ((by decide : 3 ≤ 4).trans hc)
  have e := shifted_active board bd hd
  have h : Pair (shift A b) (b-c) (b-d) := ⟨a,e,mt sub_right_inj.mp hne⟩
  exact h.impossible (by rwa [shift_size]) (by rwa [neg_sub,shift_domain,shift_size])

end
#print axioms incidence_three
#print axioms disjoint_domains
end FormalDomains
