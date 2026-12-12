import FormalReduction.Balance

/-!
The four-successive-label extension. Its conclusion also excludes
a jump to an absent zero label. Iteration then puts the original
four labels inside a doubling-stable set.
-/

namespace Research.Modulus
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}

namespace Path

theorem Moves.gap_total {f : Equiv.Perm (Cube E)} {r : Cube E → Step}
    (m : Moves A E g f r) (inj : DoubleInj A) (absent : 16*g ∉ A) :
    16 * (2 : ℤ)^E.card ≤ ∑ S, (r S).1 := by
  have gains : ∑ S, (r S).2 = 0 := by
    simp_rw [← m.change]
    exact permutation_gains_sum_zero f (fun S => S.val.card)
  have total := m.nonnegative_cost inj absent
  simp only [cost,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,gains,
    Fintype.card_coe,card_powerset,Nat.cast_pow,Nat.cast_ofNat] at total
  linarith

variable [NeZero N]

theorem Core.extension (h : Core A E g) (inj : DoubleInj A)
    (short : N < 16 * 2^E.card) : 16*g ∈ A := by
  by_contra absent
  obtain ⟨f,d,pos,step,bound,_⟩ :=
    exterior_gaps h.valid (h.inside g (by simp)) h.exterior (h.outside g (by simp))
  let r (S : Cube E) : Step := (d S,gain f S)
  have m : Moves A E g f r := by
    refine ⟨h,fun S => ?_,fun S => rfl,fun S => ?_⟩
    · change 0 < (d S : ℤ)
      exact_mod_cast pos S
    · rw [extMark_step (step S)]
      simp only [value,r,gain]
      rw [← add_sub_assoc]
  have total : (16 : ℤ)*2^E.card ≤ ∑ S, (d S : ℤ) := m.gap_total inj absent
  have main : 16*2^E.card ≤ ∑ S, d S := by exact_mod_cast total
  exact (not_le_of_gt short) (main.trans bound)

end Path

/-- Four consecutive distinct doubling labels force the next label.
This conclusion includes the case where that next label equals zero. -/
theorem four_path_extension [NeZero N] (short : N < 2^A.card)
    (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    16*g ∈ A := by
  let C := [g,2*g,4*g,8*g].toFinset
  let E := A \ C
  have sub : C ⊆ A := fun _ h => path _ (List.mem_toFinset.mp h)
  have size : C.card = 4 := List.toFinset_card_of_nodup nd
  have eq : E.card + 4 = A.card := size ▸ card_sdiff_add_card_eq_card sub
  have h : Path.Core A E g := ⟨hv,nd,path,sdiff_subset,
    fun _ hx he => (mem_sdiff.mp he).2 (List.mem_toFinset.mpr hx)⟩
  apply h.extension inj
  rw [← eq,pow_add,mul_comm] at short
  exact short

theorem double_window (inj : DoubleInj A) (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A)
    (nd : [g,2*g,4*g,8*g].Nodup) (next : 16*g ∈ A) :
    (∀ x ∈ [2*g,2*(2*g),4*(2*g),8*(2*g)], x ∈ A) ∧
    [2*g,2*(2*g),4*(2*g),8*(2*g)].Nodup := by
  constructor
  · intro x hx
    simp only [show 2*(2*g) = 4*g by ring,show 4*(2*g) = 8*g by ring,
      show 8*(2*g) = 16*g by ring,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | exact next | exact path _ (by simp)
  have d := nd.map_on (f := fun x => x+x) fun x hx y hy => inj (path _ hx) (path _ hy)
  simp only [List.map_cons,List.map_nil,← two_mul] at d
  rwa [show 4*(2*g) = 2*(4*g) by ring,
    show 8*(2*g) = 2*(8*g) by ring]

/-- Every further member of the orbit remains in the board. -/
theorem four_path_iterates [NeZero N] (short : N < 2^A.card)
    (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup)
    (k : ℕ) : (2 : ZMod N)^k*g ∈ A := by
  induction k generalizing g with
  | zero => simpa using path g (by simp)
  | succ k ih =>
    obtain ⟨mem,d⟩ := double_window inj path nd (four_path_extension short hv inj path nd)
    rw [pow_succ,mul_assoc]
    exact ih mem d

/-- A stable set containing all four given labels. No primitive
root or divisibility hypothesis is needed. -/
theorem four_path_cycle [NeZero N] (short : N < 2^A.card)
    (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    ∃ C ⊆ A, 4 ≤ C.card ∧ C.image (fun x => x+x) = C := by
  classical
  let reach (x : ZMod N) := ∃ k : ℕ, (2 : ZMod N)^k*g = x
  let C := A.filter reach
  have sub : C ⊆ A := filter_subset _ _
  have mem (k : ℕ) : (2 : ZMod N)^k*g ∈ C :=
    mem_filter.mpr ⟨four_path_iterates short hv inj path nd k, k,rfl⟩
  have contains : [g,2*g,4*g,8*g].toFinset ⊆ C := by
    intro x hx
    have e := List.mem_toFinset.mp hx
    simp at e
    rcases e with rfl | rfl | rfl | rfl
    · simpa using mem 0
    · simpa using mem 1
    · simpa [show (2 : ZMod N)^2 = 4 by ring] using mem 2
    · simpa [show (2 : ZMod N)^3 = 8 by ring] using mem 3
  have bound := card_le_card contains
  rw [List.toFinset_card_of_nodup nd] at bound
  refine ⟨C,sub,bound,eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨k,rfl⟩ := (mem_filter.mp hx).2
    rw [← two_mul,← mul_assoc,← pow_succ']
    exact mem _
  · rw [card_image_of_injOn (inj.mono (show (↑C : Set (ZMod N)) ⊆ ↑A from fun _ hx => sub hx))]

end Research.Modulus

#print axioms Research.Modulus.four_path_extension
#print axioms Research.Modulus.four_path_cycle
