import FormalDomains.Direct

/-! Self intersections and the two prescribed labels when v+2z is present. -/

namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A B : Finset (ZMod M)} {v z w y : ZMod M}
  {R : Finset (Rule M)} {r : Rule M}

def massSum (B : Finset (ZMod M)) (R : Finset (Rule M)) := total R (pos B) (neg B)

theorem pos_miss (hb : w ∈ B) (r : Rule M) : w ∉ pos B r := fun e => (mem_sdiff.mp e).2 hb
theorem neg_miss (hb : w ∈ B) (r : Rule M) : w ∉ neg B r := fun e => (mem_sdiff.mp e).2 hb

structure Gain (A B : Finset (ZMod M)) (R : Finset (Rule M)) (w : ZMod M) : Prop
    extends Fixed A R (pos B) (neg B) w where
  gain : ∀ r ∈ R, (FormalDomains.pos B r).card = (FormalDomains.neg B r).card + 1

namespace Gain

theorem cross (g : Gain A B R w) (board : Board A) : Crossing R (pos B) (neg B) :=
  g.toFixed.crossing_of_gain board.valid g.gain

theorem nonsing (g : Gain A B R w) (miss : w ∉ A) : ∀ r ∈ R, 1 ≤ (neg B r).card :=
  fun i hi => gain_negative (g.pos i hi) (g.shift i hi) miss (g.gain i hi)

theorem basic [NeZero M] (g : Gain A B R w) (board : Board A) : massSum B R ≤ 1/2 :=
  (g.cross board).support_one g.disj (fun i hi => by rw [g.gain i hi]; omega)

theorem absent [NeZero M] (g : Gain A B R w) (board : Board A) (miss : w ∉ A) :
    massSum B R ≤ 9/32 :=
  g.toFixed.gain_one board g.gain (g.nonsing miss)

theorem two_pins [NeZero M] (g : Gain A B R w) (board : Board A)
    (pins : ∀ r ∈ R, v ∈ pos B r ∧ y ∈ neg B r) : massSum B R ≤ 1/8 := by
  have hp : ∀ r ∈ R, ({v} : Finset _) ⊆ pos B r :=
    fun r hr => singleton_subset_iff.mpr (pins r hr).1
  have hq : ∀ r ∈ R, ({y} : Finset _) ⊆ neg B r :=
    fun r hr => singleton_subset_iff.mpr (pins r hr).2
  have f := g.toFixed.strip hp hq
  have gain : ∀ r ∈ R, (pos B r \ {v}).card = (neg B r \ {y}).card + 1 := by
    intro i hi
    have cp := card_sdiff_add_card_eq_card (hp i hi)
    have cq := card_sdiff_add_card_eq_card (hq i hi)
    rw [card_singleton] at cp cq
    have e := g.gain i hi
    omega
  have half := (f.crossing_of_gain board.valid gain).support_one f.disj
    (fun r hr => by rw [gain r hr]; omega)
  rw [massSum,total,sum_mass_strip hp hq,card_singleton,card_singleton,
    show mass 1 1 = 1/4 by norm_num [mass]]
  unfold total at half
  linarith

end Gain

namespace Active

def selfRows (h : Active A w) := (reverse h h (Subset.refl (L A w))).rows

theorem self_count (h : Active A w) : 2 * density A (L A w) ≤ massSum {w} h.selfRows := by
  have sub := Subset.refl (L A w)
  have f : (reverse h h sub).Frozen {w} := by
    intro i hi j hj u hu
    rw [mem_singleton.mp hu]
    exact Or.inl (iff_of_false (read_miss (mem_inter.mp hi).1) (read_miss (mem_inter.mp hj).1))
  have c := (reverse h h sub).count (singleton_subset_iff.mpr h.label) f
  rw [card_singleton,pow_one] at c
  exact c

theorem self_pins (h : Active A w) (hr : r ∈ h.selfRows) :
    r.1 ∩ {w} = ∅ ∧ r.2 ∩ {w} = {w} := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨a,b⟩ := mem_inter.mp hi
  change (read A w i \ dualRead A w i) ∩ {w} = ∅ ∧
    (dualRead A w i \ read A w i) ∩ {w} = {w}
  have miss := read_miss a
  have hit := dual_hit b h
  constructor
  · exact disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr
      fun e => miss (mem_sdiff.mp e).1)
  · exact inter_eq_right.mpr (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hit,miss⟩))

theorem self_gain (h : Active A w) : Gain A {w} h.selfRows (triple w) := by
  let m := reverse h h (Subset.refl (L A w))
  constructor
  · have f := m.fixed.trim_of_common (X:=∅) (Y:={w}) (C:={w})
      (fun r hr => (h.self_pins hr).1) (fun r hr => (h.self_pins hr).2)
    rw [show w+w - disp ∅ {w} = triple w by simp [disp,triple]] at f
    exact f
  · intro r hr
    obtain ⟨p,q⟩ := h.self_pins hr
    simpa using (m.trim_rule hr p q).1

theorem self_basic [NeZero M] (h : Active A w) : density A (L A w) ≤ 1/4 := by
  linarith [h.self_count,h.self_gain.basic h.board]

theorem self_absent [NeZero M] (h : Active A w) (miss : triple w ∉ A) :
    density A (L A w) ≤ 9/64 := by
  linarith [h.self_count,h.self_gain.absent h.board miss]

end Active

def tail (v z : ZMod M) := v+z+z

namespace Pair

theorem tail_ne (h : Pair A v z) : tail v z ≠ z := by
  intro e
  apply h.sum_ne
  unfold tail at e
  linear_combination e

theorem self_pins (h : Pair A v z) (present : tail v z ∈ A)
    (hr : r ∈ h.b.selfRows) : v ∈ pos {z} r ∧ tail v z ∈ neg {z} r := by
  have g := h.b.self_gain
  have len := g.gain r hr
  have sum := g.shift r hr
  have missp := pos_miss (mem_singleton_self z) r
  have missq := neg_miss (mem_singleton_self z) r
  have dup := distinct_repeat h.a.board.valid
    ((Supported.of_sub (g.pos r hr)).cons h.a.label)
    (((Supported.of_sub (g.neg r hr)).cons present).cons h.b.label)
    (by simp only [Multiset.card_cons,card_val,len])
    (by
      simp only [Multiset.sum_cons]
      unfold disp triple at sum
      unfold tail
      linear_combination sum)
    (by
      intro eq
      have mem : z ∈ v ::ₘ (pos {z} r).val := by rw [eq]; exact Multiset.mem_cons_self ..
      exact missp ((Multiset.mem_cons.mp mem).resolve_left h.ne.symm))
  constructor
  · by_contra miss
    exact dup.1 (Multiset.nodup_cons.mpr ⟨miss,(pos {z} r).nodup⟩)
  · by_contra miss
    exact dup.2 (Multiset.nodup_cons.mpr ⟨fun e => (Multiset.mem_cons.mp e).elim
      h.tail_ne.symm missq,Multiset.nodup_cons.mpr ⟨miss,(neg {z} r).nodup⟩⟩)

theorem self_present [NeZero M] (h : Pair A v z) (present : tail v z ∈ A) :
    density A (L A z) ≤ 1/16 := by
  have f := h.b.self_gain.two_pins h.a.board (fun _ hr => h.self_pins present hr)
  linarith [h.b.self_count]

end Pair
end
end FormalDomains
