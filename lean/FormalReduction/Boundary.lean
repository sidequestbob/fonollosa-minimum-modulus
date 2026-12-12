import FormalReduction.LiftTest
import FormalReduction.Certificates

/-!
The small-size hypotheses of the general reduction discharged in
the kernel. In the only lifted case we normalize at the actual
split, avoiding any assumption on the distribution of its labels.
-/

namespace Research.Modulus
open Finset

namespace Small

variable {N k a c m : ℕ}

theorem excludes (h : emptyRange k a c = true)
    (lo : a ≤ N) (hi : N < a+c) {xs : List ℕ}
    (mem : xs ∈ anchored N k) : False := by
  have within : N ∈ List.range' a c := by
    refine List.mem_range'.mpr ⟨N-a,by omega,?_⟩
    rw [one_mul]
    omega
  have empty := List.isEmpty_iff.mp (List.all_eq_true.mp h N within)
  rw [empty] at mem
  contradiction

theorem five_moduli {xs : List ℕ} (mem : xs ∈ anchored N 4)
    (lo : 16 ≤ N) (hi : N < 32) : N = 28 ∨ N = 30 ∨ N = 31 := by
  by_cases h : N < 22
  · exact (excludes five_labels_A lo h mem).elim
  by_cases h' : N < 25
  · exact (excludes five_labels_B (by omega) h' mem).elim
  by_cases h'' : N < 28
  · exact (excludes five_labels_C (by omega) h'' mem).elim
  by_cases e : N = 29
  · exact (excludes five_labels_29 (by omega) (by omega) mem).elim
  omega

theorem small_minimum (hN : 0 < N) {A : Finset (ZMod N)}
    (lo : 2 ≤ A.card) (hi : A.card ≤ 5) (lt : N < 2^A.card)
    (hv : Valid A) : threshold A.card ≤ N := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.card)
  have lower := Witness.subset_sum_floor hv ha
  let B := A.image (fun x => 1*x+(-a))
  have aff : AffineEquivalent A B := ⟨1,-a,isUnit_one,rfl⟩
  have zero : 0 ∈ B := mem_image.mpr ⟨a,ha,by simp⟩
  obtain ⟨xs,mem,_⟩ := anchored_representation (aff.valid hv) zero
  rw [← aff.card_eq] at mem
  by_cases two : A.card = 2
  · rw [two] at lower ⊢
    exact (by decide : threshold 2 ≤ 2^(2-1)).trans lower
  by_cases three : A.card = 3
  · rw [three] at lower mem ⊢
    by_contra! h
    exact excludes three_labels lower (lt_of_lt_of_le h (by decide)) mem
  by_cases four : A.card = 4
  · rw [four] at lower mem ⊢
    by_contra! h
    exact excludes four_labels lower (lt_of_lt_of_le h (by decide)) mem
  rw [show A.card = 5 by omega] at lower mem lt ⊢
  rcases five_moduli mem lower lt with rfl | rfl | rfl <;> decide

theorem split_at_zero [NeZero m] {B : Finset (ZMod (2*m))}
    (zero : 0 ∈ B) (mate : (m : ZMod (2*m)) ∈ B)
    (card : B.card = 6) (short : m < 32) (hv : Valid B) (hn : ¬ DoubleInj B) :
    BinaryForm (B.image (foldMap m)) := by
  obtain ⟨vd,size⟩ := fold_preserves hv hn
  have size' : (B.image (foldMap m)).card = 5 := by omega
  have zero' : 0 ∈ B.image (foldMap m) := mem_image.mpr ⟨0,zero,map_zero _⟩
  obtain ⟨xs,mem,down,len,nd,bound⟩ := anchored_representation vd zero'
  have floor := Witness.subset_sum_floor vd zero'
  rw [size'] at floor mem len
  have opt := five_moduli mem floor short
  have ok : classified m = true := by
    rcases opt with rfl | rfl | rfl
    · exact fifth_28
    · exact fifth_30
    · exact fifth_31
  have lift := liftTest_complete hv zero down (by omega) nd bound mate
  have tested := List.all_eq_true.mp ok xs mem
  simp only [lift, Bool.not_true, Bool.or_false] at tested
  have binary := binaryTest_sound (by rw [down,size',len]) (by rw [len]; exact floor) tested
  rw [down,len] at binary
  unfold BinaryForm
  rw [size']
  rcases opt with rfl | rfl | rfl
  · exact ⟨2,by decide,by decide,by decide,binary⟩
  · exact ⟨1,by decide,by decide,by decide,binary⟩
  · exact ⟨0,by decide,by decide,by decide,binary⟩

theorem six_split {A : Finset (ZMod (2*m))} (hm : 0 < m)
    (short : m < 32) (card : A.card = 6) (hv : Valid A) (hn : ¬ DoubleInj A) :
    BinaryForm (A.image (foldMap m)) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber hn
  let B := A.image (fun x => 1*x+(-a))
  have aff : AffineEquivalent A B := ⟨1,-a,isUnit_one,rfl⟩
  have zero : 0 ∈ B := mem_image.mpr ⟨a,ha,by simp⟩
  have mate : (m : ZMod (2*m)) ∈ B := mem_image.mpr ⟨a+m,hb,by simp⟩
  have basic := split_at_zero zero mate (aff.card_eq.symm.trans card)
    short (aff.valid hv) (fun d => hn (aff.symm.doubleInj d))
  have below : AffineEquivalent (A.image (foldMap m)) (B.image (foldMap m)) := by
    refine ⟨1,-foldMap m a,isUnit_one,?_⟩
    simp only [B,image_image,Function.comp_def,one_mul,map_add,map_neg]
  obtain ⟨j,hj,eq,bound,binary⟩ := basic
  unfold BinaryForm
  rw [below.card_eq]
  exact ⟨j,hj,eq,bound,below.trans binary⟩

end Small

/-- All direct and lifted small cases used by the induction. -/
theorem smallReduction_proved : SmallReduction :=
  ⟨fun _ _ hN lo hi lt hv => Small.small_minimum hN lo hi lt hv,
   fun _ _ hm short card hv hn => Small.six_split hm short card hv hn⟩

end Research.Modulus

#print axioms Research.Modulus.smallReduction_proved
