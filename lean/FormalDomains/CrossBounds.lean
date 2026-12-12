import FormalDomains.Cross

/-! Quantitative consequences for a reflected pair of distinct sources. -/

namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A : Finset (ZMod M)} {v z : ZMod M}
  {X : Finset (Grid M)} {r : Rule M}

namespace Pair

def crossRows (h : Pair A v z) := (reverse h.a h.b (Subset.refl (K A v z))).rows

theorem cross_count (h : Pair A v z) : 4 * density A (K A v z) ≤ massSum {v,z} h.crossRows := by
  have sub := Subset.refl (K A v z)
  have c := (reverse h.a h.b sub).count h.both (h.cross_frozen sub)
  rw [card_pair h.ne,show (2:ℚ)^2 = 4 by norm_num] at c
  exact c

theorem cross_rows (h : Pair A v z) : Rows A h.crossRows (pos {v,z}) (neg {v,z}) :=
  (reverse h.a h.b (Subset.refl (K A v z))).residual_rows h.a.board
    (h.cross_frozen (Subset.refl _))

theorem cross_cross (h : Pair A v z) : Crossing h.crossRows (pos {v,z}) (neg {v,z}) :=
  (reverse h.a h.b (Subset.refl (K A v z))).residual_cross h.a.board
    (h.cross_frozen (Subset.refl _))

theorem cross_big (h : Pair A v z) (sub : X ⊆ K A v z) (hr : r ∈ (reverse h.a h.b sub).rows) :
    1 ≤ (pos {v,z} r).card := by
  rcases h.cross_cases sub hr with ⟨len,_⟩ | ⟨len,_⟩ | ⟨len,_⟩ <;> omega

theorem cross_basic [NeZero M] (h : Pair A v z) : density A (K A v z) ≤ 1/8 := by
  have f : massSum {v,z} h.crossRows ≤ 1/2 :=
    h.cross_cross.support_one h.cross_rows.disj (fun _ hr =>
      (h.cross_big (Subset.refl _) hr).trans (Nat.le_add_right ..))
  linarith [h.cross_count]

theorem cross_extra [NeZero M] (h : Pair A v z) (next : triple v ∈ A)
    (diff : triple v ≠ z) : density A (K A v z \ Hstar A v) ≤ 1/16 := by
  have sub : K A v z \ Hstar A v ⊆ K A v z := sdiff_subset
  have c := (reverse h.a h.b sub).half_extra h.a.board h.both (h.cross_frozen sub) next
    (by simp [diff,h.a.triple_ne])
    (fun _ hx => next_miss h.a (mem_inter.mp (sub hx)).1 (mem_sdiff.mp hx).2)
    (fun _ hr => h.cross_big sub hr)
  rw [card_pair h.ne] at c
  linarith

theorem cross_zero (h : Pair A v z) (next : triple v ∈ A) (other : triple z ∈ A) :
    density A (K A v z) = 0 := by
  have empty : K A v z = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have sub := Subset.refl (K A v z)
    have hr := (reverse h.a h.b sub).signs_mem hx
    rcases h.cross_cases sub hr with ⟨_,_,a⟩ | ⟨_,_,b⟩ | ⟨_,b,_⟩
    · exact a other
    · exact b next
    · exact b next
  simp [empty,density]

theorem cross_mixed (h : Pair A v z) (miss : tail v z ∉ A) (other : tail z v ∉ A) :
    Mixed A h.crossRows (pos {v,z}) (neg {v,z}) (tail v z) (tail z v) := by
  refine ⟨h.cross_rows,h.cross_cross,?_,?_⟩
  · intro r hr
    rcases h.cross_cases (Subset.refl _) hr with ⟨c,d,_⟩ | ⟨c,d,_⟩ | ⟨c,_⟩
    · exact Or.inl ⟨c,gain_negative (h.cross_rows.pos r hr) d miss c⟩
    · exact Or.inl ⟨c,gain_negative (h.cross_rows.pos r hr) d other c⟩
    · exact Or.inr c
  · intro r hr sm
    rcases h.cross_cases (Subset.refl _) hr with ⟨_,d,_⟩ | ⟨_,d,_⟩ | ⟨c,_⟩
    · exact Or.inl d
    · exact Or.inr d
    · unfold Small at sm; omega

theorem cross_absent [NeZero M] (h : Pair A v z) (miss : tail v z ∉ A)
    (other : tail z v ∉ A) : density A (K A v z) ≤ 5/64 := by
  have f : massSum {v,z} h.crossRows ≤ 5/16 := (h.cross_mixed miss other).bound h.a.board
  linarith [h.cross_count]

theorem cross_gain (h : Pair A v z) (next : triple v ∈ A) :
    Gain A {v,z} h.crossRows (tail v z) := by
  have f (r) (hr : r ∈ h.crossRows) :
      (pos {v,z} r).card = (neg {v,z} r).card+1 ∧
        disp (pos {v,z} r) (neg {v,z} r) = tail v z := by
    rcases h.cross_cases (Subset.refl _) hr with ⟨c,d,_⟩ | ⟨_,_,b⟩ | ⟨_,b,_⟩
    · exact ⟨c,d⟩
    · exact (b next).elim
    · exact (b next).elim
  exact ⟨⟨h.cross_rows,fun r hr => (f r hr).2⟩,fun r hr => (f r hr).1⟩

end Pair
end
end FormalDomains
