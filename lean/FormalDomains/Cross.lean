import FormalDomains.Self

/-! The three possible crossing types and the simplification in the
presence of a next step. Work before stripping to exclude a negative
prescribed position. This handles both possible signs of the other
one at the same time. -/

namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A P Q : Finset (ZMod M)} {v z : ZMod M}
  {X : Finset (Grid M)} {r : Rule M}

namespace Pair

theorem has_negative (h : Pair A v z) (hp : P ⊆ A) (hq : Q ⊆ A)
    (len : P.card = Q.card) (sum : disp P Q = v+z) : v ∈ Q ∨ z ∈ Q := by
  by_contra! e
  have dup := distinct_repeat h.a.board.valid
    (((Supported.of_sub hp).cons h.a.zero).cons h.a.zero)
    (((Supported.of_sub hq).cons h.b.label).cons h.a.label)
    (by simp only [Multiset.card_cons,card_val,len])
    (by simp only [Multiset.sum_cons]; unfold disp at sum; linear_combination sum)
    (by
      intro eq
      have nd : (v ::ₘ z ::ₘ Q.val).Nodup := Multiset.nodup_cons.mpr
        ⟨fun f => (Multiset.mem_cons.mp f).elim h.ne e.1,
          Multiset.nodup_cons.mpr ⟨e.2,Q.nodup⟩⟩
      rw [← eq,Multiset.nodup_cons] at nd
      exact nd.1 (Multiset.mem_cons_self ..))
  exact dup.2 (Multiset.nodup_cons.mpr
    ⟨fun f => (Multiset.mem_cons.mp f).elim h.ne e.1,Multiset.nodup_cons.mpr ⟨e.2,Q.nodup⟩⟩)

theorem stops (h : Pair A v z) (hp : P ⊆ A) (hq : Q ⊆ A)
    (len : P.card = Q.card) (sum : disp P Q = v+z)
    (pv : v ∉ P) (pz : z ∉ P) (hit : v ∈ Q) : triple v ∉ A := by
  intro next
  have less := card_erase_add_one hit
  have sub : Q.erase v ⊆ A := (erase_subset _ _).trans hq
  have ins : v + (Q.erase v).val.sum = Q.val.sum := by
    rw [← Multiset.sum_cons,← insert_val_of_notMem (notMem_erase _ _),insert_erase hit]
  have dup := distinct_repeat h.a.board.valid
    ((Supported.of_sub hp).cons h.a.label)
    (((Supported.of_sub sub).cons next).cons h.b.label)
    (by simp only [Multiset.card_cons,card_val]; omega)
    (by
      simp only [Multiset.sum_cons]
      unfold disp at sum
      unfold triple
      linear_combination sum - ins)
    (by
      intro eq
      have mem : z ∈ v ::ₘ P.val := by rw [eq]; exact Multiset.mem_cons_self ..
      exact pz ((Multiset.mem_cons.mp mem).resolve_left h.ne.symm))
  exact dup.1 (Multiset.nodup_cons.mpr ⟨pv,P.nodup⟩)

theorem cross_frozen (h : Pair A v z) (sub : X ⊆ K A v z) :
    (reverse h.a h.b sub).Frozen {v,z} := by
  intro i hi j hj u hu
  rcases mem_insert.mp hu with rfl | e
  · exact Or.inl (iff_of_false (read_miss (mem_inter.mp (sub hi)).1)
      (read_miss (mem_inter.mp (sub hj)).1))
  · rw [mem_singleton.mp e]
    exact Or.inr (iff_of_true (dual_hit (mem_inter.mp (sub hi)).2 h.b)
      (dual_hit (mem_inter.mp (sub hj)).2 h.b))

theorem cross_avoid (h : Pair A v z) (sub : X ⊆ K A v z)
    (hr : r ∈ (reverse h.a h.b sub).rows) : v ∉ r.1 ∧ z ∉ r.1 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨s,t⟩ := mem_inter.mp (sub hi)
  exact ⟨fun e => read_miss s (mem_sdiff.mp e).1,fun e => (mem_sdiff.mp e).2 (dual_hit t h.b)⟩

theorem cross_cases (h : Pair A v z) (sub : X ⊆ K A v z)
    (hr : r ∈ (reverse h.a h.b sub).rows) :
    ((pos {v,z} r).card = (neg {v,z} r).card+1 ∧
      disp (pos {v,z} r) (neg {v,z} r) = tail v z ∧ triple z ∉ A) ∨
    ((pos {v,z} r).card = (neg {v,z} r).card+1 ∧
      disp (pos {v,z} r) (neg {v,z} r) = tail z v ∧ triple v ∉ A) ∨
    ((pos {v,z} r).card = (neg {v,z} r).card+2 ∧ triple v ∉ A ∧ triple z ∉ A) := by
  let m := reverse h.a h.b sub
  have p := m.fixed.pos _ hr
  have q := m.fixed.neg _ hr
  have l := m.balanced r hr
  have s := m.fixed.shift _ hr
  obtain ⟨pv,pz⟩ := h.cross_avoid sub hr
  have a := h.stops p q l s pv pz
  have b := h.swap.stops p q l (s.trans (add_comm _ _)) pz pv
  have hp : r.1 ∩ {v,z} = ∅ := by
    apply disjoint_iff_inter_eq_empty.mp
    exact disjoint_left.mpr fun _ e f => (mem_insert.mp f).elim (fun k => pv (k ▸ e))
      (fun k => pz ((mem_singleton.mp k) ▸ e))
  by_cases u : v ∈ r.2
  · by_cases w : z ∈ r.2
    · have hq : r.2 ∩ {v,z} = {v,z} :=
        inter_eq_right.mpr (insert_subset u (singleton_subset_iff.mpr w))
      have c := (m.trim_rule hr hp hq).1
      rw [card_empty,add_zero,card_pair h.ne] at c
      exact Or.inr (Or.inr ⟨c,a u,b w⟩)
    · have hq : r.2 ∩ {v,z} = {v} := by
        ext x
        rw [mem_inter,mem_insert,mem_singleton,mem_singleton]
        constructor
        · rintro ⟨e,k | rfl⟩
          · exact k
          · exact (w e).elim
        · rintro rfl
          exact ⟨u,Or.inl rfl⟩
      obtain ⟨c,d⟩ := m.trim_rule hr hp hq
      rw [card_empty,add_zero,card_singleton] at c
      refine Or.inr (Or.inl ⟨c,?_,a u⟩)
      rw [d]; simp [disp,tail]; abel
  · have w := (h.has_negative p q l s).resolve_left u
    have hq : r.2 ∩ {v,z} = {z} := by
      ext x
      rw [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨e,rfl | k⟩
        · exact (u e).elim
        · exact k
      · rintro rfl
        exact ⟨w,Or.inr rfl⟩
    obtain ⟨c,d⟩ := m.trim_rule hr hp hq
    rw [card_empty,add_zero,card_singleton] at c
    refine Or.inl ⟨c,?_,b w⟩
    rw [d]; simp [disp,tail]

end Pair
end
end FormalDomains
