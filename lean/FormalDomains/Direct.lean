import FormalDomains.Pair

/-! The direct intersection. Pinning one additional missing position
saves the need for any detailed singleton classification. -/

namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A B P Q : Finset (ZMod M)} {v z t : ZMod M}
  {X : Finset (Grid M)} {x : Grid M}

theorem Masks.trim_rule (m : Masks A X v) {r : Rule M} (hr : r ∈ m.rows)
    (hp : r.1 ∩ B = P) (hq : r.2 ∩ B = Q) :
    (pos B r).card + P.card = (neg B r).card + Q.card ∧
    disp (pos B r) (neg B r) = v - disp P Q := by
  subst P Q
  constructor
  · rw [pos,neg,card_sdiff_add_card_inter,card_sdiff_add_card_inter]
    exact m.balanced r hr
  · have eq := disp_strip (inter_subset_left (s₁:=r.1) (s₂:=B))
      (inter_subset_left (s₁:=r.2) (s₂:=B))
    rw [sdiff_inter_self_left,sdiff_inter_self_left,m.fixed.shift r hr] at eq
    exact eq

theorem Masks.half_extra [NeZero M] (m : Masks A X v) (board : Board A)
    (sub : B ⊆ A) (freeze : m.Frozen B) (ha : t ∈ A) (hb : t ∉ B)
    (miss : ∀ i ∈ X, t ∉ m.left i) (big : ∀ r ∈ m.rows, 1 ≤ (pos B r).card) :
    2^(B.card+1) * density A X ≤ 1/2 := by
  rw [← card_insert_of_notMem hb]
  apply m.half board (insert_subset ha sub)
  · intro i hi j hj u hu
    rcases mem_insert.mp hu with rfl | e
    · exact Or.inl (iff_of_false (miss i hi) (miss j hj))
    · exact freeze i hi j hj u e
  · intro r hr
    have l := big r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    have eq : pos (insert t B) (m.signs i) = pos B (m.signs i) := by
      ext u
      rw [pos,pos,mem_sdiff,mem_sdiff,mem_insert]
      constructor
      · exact fun ⟨p,q⟩ => ⟨p,fun e => q (Or.inr e)⟩
      · rintro ⟨p,q⟩
        refine ⟨p,?_⟩
        rintro (rfl | e)
        · exact miss i hi (mem_sdiff.mp p).1
        · exact q e
    rw [eq]
    omega

namespace Pair

theorem direct_hits (h : Pair A v z) (hx : x ∈ J A v z) :
    z ∈ read A v x ∧ v ∈ read A z x := by
  obtain ⟨i,j⟩ := mem_inter.mp hx
  have len := (direct h.a h.b (Subset.refl (J A v z))).length x hx
  have sum := (direct h.a h.b (Subset.refl (J A v z))).sum x hx
  change (read A v x).card = (read A z x).card at len
  change (read A v x).val.sum - (read A z x).val.sum = v-z at sum
  have dup := distinct_repeat h.a.board.valid
    ((Supported.of_sub (read_sub i)).cons h.b.label)
    ((Supported.of_sub (read_sub j)).cons h.a.label)
    (by rw [Multiset.card_cons,Multiset.card_cons,card_val,card_val,len])
    (by rw [Multiset.sum_cons,Multiset.sum_cons]; linear_combination sum)
    (by
      intro eq
      have mem : v ∈ z ::ₘ (read A v x).val := by rw [eq]; exact Multiset.mem_cons_self ..
      exact read_miss i ((Multiset.mem_cons.mp mem).resolve_left h.ne))
  exact ⟨of_not_not fun miss => dup.1 (Multiset.nodup_cons.mpr ⟨miss,(read A v x).nodup⟩),
    of_not_not fun miss => dup.2 (Multiset.nodup_cons.mpr ⟨miss,(read A z x).nodup⟩)⟩

theorem direct_frozen (h : Pair A v z) (sub : X ⊆ J A v z) :
    (direct h.a h.b sub).Frozen {v,z} := by
  intro i hi j hj u hu
  rcases mem_insert.mp hu with rfl | e
  · exact Or.inl (iff_of_false (read_miss (mem_inter.mp (sub hi)).1)
      (read_miss (mem_inter.mp (sub hj)).1))
  · have : u = z := mem_singleton.mp e
    subst u
    exact Or.inl (iff_of_true (h.direct_hits (sub hi)).1 (h.direct_hits (sub hj)).1)

theorem direct_pins (h : Pair A v z) (sub : X ⊆ J A v z)
    (r : Rule M) (hr : r ∈ (direct h.a h.b sub).rows) :
    r.1 ∩ {v,z} = {z} ∧ r.2 ∩ {v,z} = {v} := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨s,t⟩ := mem_inter.mp (sub hi)
  obtain ⟨p,q⟩ := h.direct_hits (sub hi)
  change (read A v i \ read A z i) ∩ {v,z} = {z} ∧
    (read A z i \ read A v i) ∩ {v,z} = {v}
  constructor
  · ext u
    rw [mem_inter,mem_insert,mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨⟨a,_⟩,rfl | e⟩
      · exact (read_miss s a).elim
      · exact e
    · rintro rfl
      exact ⟨⟨p,read_miss t⟩,Or.inr rfl⟩
  · ext u
    rw [mem_inter,mem_insert,mem_sdiff,mem_singleton,mem_singleton]
    constructor
    · rintro ⟨⟨a,_⟩,e | rfl⟩
      · exact e
      · exact (read_miss t a).elim
    · rintro rfl
      exact ⟨⟨q,read_miss s⟩,Or.inl rfl⟩

theorem direct_fixed (h : Pair A v z) (sub : X ⊆ J A v z) :
    Fixed A (direct h.a h.b sub).rows (pos {v,z}) (neg {v,z}) (v+v-(z+z)) := by
  have f := (direct h.a h.b sub).fixed.trim_of_common
    (X:={z}) (Y:={v}) (C:={v,z})
    (fun r hr => (h.direct_pins sub r hr).1)
    (fun r hr => (h.direct_pins sub r hr).2)
  rw [show v-z-disp {z} {v} = v+v-(z+z) by simp [disp]; abel] at f
  exact f

theorem direct_bal (h : Pair A v z) (sub : X ⊆ J A v z) :
    ∀ r ∈ (direct h.a h.b sub).rows, (pos {v,z} r).card = (neg {v,z} r).card := by
  intro r hr
  obtain ⟨p,q⟩ := h.direct_pins sub r hr
  exact Nat.add_right_cancel (by simpa only [card_singleton] using
    ((direct h.a h.b sub).trim_rule hr p q).1 : (pos {v,z} r).card+1 = (neg {v,z} r).card+1)

theorem direct_bound [NeZero M] (h : Pair A v z) : density A (J A v z) < 1/12 := by
  have sub := Subset.refl (J A v z)
  have f := h.direct_fixed sub
  have est : total _ _ _ < 1/3 :=
    f.balanced_strict h.a.board (h.direct_bal sub) h.double_ne
  have c := (direct h.a h.b sub).count h.both (h.direct_frozen sub)
  rw [card_pair h.ne] at c
  linarith

theorem direct_zero (h : Pair A v z) (e : triple v = z) :
    density A (J A v z \ Hstar A v) = 0 := by
  have empty : J A v z \ Hstar A v = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,miss⟩ := mem_sdiff.mp hx
    exact next_miss h.a (mem_inter.mp hx).1 miss (e ▸ (h.direct_hits hx).1)
  simp [empty,density]

theorem direct_extra [NeZero M] (h : Pair A v z) (next : triple v ∈ A) :
    density A (J A v z \ Hstar A v) ≤ 1/16 := by
  by_cases eq : triple v = z
  · rw [h.direct_zero eq]; norm_num
  have sub : J A v z \ Hstar A v ⊆ J A v z := sdiff_subset
  have c := (direct h.a h.b sub).half_extra h.a.board h.both (h.direct_frozen sub) next
    (by simp [eq,h.a.triple_ne])
    (fun _ hx => next_miss h.a (mem_inter.mp (sub hx)).1 (mem_sdiff.mp hx).2)
    (fun r hr => by
      have pos := displaced_positive ((h.direct_fixed sub).shift r hr) h.double_ne
      rw [h.direct_bal sub r hr] at pos ⊢
      omega)
  rw [card_pair h.ne] at c
  linarith

end Pair
end
end FormalDomains
