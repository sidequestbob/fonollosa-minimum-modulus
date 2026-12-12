import FormalOptimum.UniqueCenter

/-! A direct test for a doubling cycle on a given list of labels. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

open Orbit Deletion
variable {C D S T : Finset (ZMod M)} {g x y z : ZMod M}

 
open Research.Modulus.Small
variable {r : ℕ}

lemma period_set (hg : g ≠ 0) (hr : 2 ≤ r) (wrap : Orbit.iterate g r = g)
    (inA : ∀ i < r, Orbit.iterate g i + v ∈ A) (hv : Valid A) :
    Centered A v ((range r).image (Orbit.iterate g)) := by
  refine ⟨hv,?_,?_,?_⟩
  · have ne : Orbit.iterate g 0 ≠ Orbit.iterate g 1 := by
      rw [show 1 = Nat.succ 0 by rfl,Orbit.iterate_step,Orbit.iterate_zero]
      exact fun e => hg (by linear_combination -e)
    exact one_lt_card.mpr ⟨_,mem_image_of_mem _ (mem_range.mpr (by omega : 0 < r)),
      _,mem_image_of_mem _ (mem_range.mpr (by omega : 1 < r)),ne⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact inA i (mem_range.mp hi)
  symm
  apply eq_of_subset_of_card_le _ card_image_le
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have := mem_range.mp hi
  cases i with
  | zero =>
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_range.mpr (by omega : r-1 < r)),by
      rw [← Orbit.iterate_step,Nat.sub_add_cancel (by omega : 1 ≤ r),wrap,Orbit.iterate_zero]⟩
  | succ k =>
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_range.mpr (by omega : k < r)),
      (Orbit.iterate_step g k).symm⟩

def inList (r : ℕ) (L : List (ZMod M)) : Bool :=
  L.any fun x => L.any fun y =>
    let g := y-x
    let v := x-g
    decide (g ≠ 0 ∧ Orbit.iterate g r = g) &&
      (List.range r).all (fun i => Orbit.iterate g i + v ∈ L)

def hasCycle (r n M : ℕ) : Bool :=
  (anchored M (n-1)).all fun xs => inList r (xs.map (Nat.cast : ℕ → ZMod M))

lemma cycle_witness {L : List (ZMod M)} (hv : Valid L.toFinset)
    (hr : 2 ≤ r) (ok : inList r L = true) : ∃ c C, Centered L.toFinset c C := by
  obtain ⟨x,_,h⟩ := List.any_eq_true.mp ok
  obtain ⟨y,_,pass⟩ := List.any_eq_true.mp h
  dsimp only at pass
  rw [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  exact ⟨_,_,period_set pass.1.1 hr pass.1.2
    (fun i hi => List.mem_toFinset.mpr (of_decide_eq_true (pass.2 i (List.mem_range.mpr hi)))) hv⟩

theorem find_center [NeZero M] (hv : Valid A) (size : A.card = n) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (ok : hasCycle r n M = true) : ∃ c C, Centered A c C := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.card)
  have aff := moved_aff a A
  have good := aff.valid hv
  have zero : 0 ∈ moved a A := mem_image.mpr ⟨a,ha,sub_self a⟩
  obtain ⟨xs,mem,down,_⟩ := anchored_representation good zero
  rw [← aff.card_eq,size] at mem
  have test := List.all_eq_true.mp ok xs mem
  rw [← down] at good
  obtain ⟨v,C,hC⟩ := cycle_witness good hr test
  rw [← down] at aff
  obtain ⟨c,D,hD,_⟩ := hC.transport aff.symm
  exact ⟨c,D,hD⟩

end
#print axioms find_center
end FormalOptimum
