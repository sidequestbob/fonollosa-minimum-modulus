import FormalOptimum.MaxCycle
import FormalOptimum.AllCounts

/-! Each admissible form has its own uniquely determined center and doubling cycle. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

open Orbit Deletion
variable {C D S T : Finset (ZMod M)} {g x y z : ZMod M}


lemma Centered.transport {B : Finset (ZMod M)} (h : Centered A u C)
    (aff : AffineEquivalent A B) :
    ∃ c D, Centered B c D ∧ D.card = C.card := by
  obtain ⟨a,b,unit,rep⟩ := aff
  let D := C.image (fun z => a*z)
  have size : D.card = C.card := card_image_of_injective _ unit.mul_right_injective
  have ok : Valid B := AffineEquivalent.valid ⟨a,b,unit,rep⟩ h.valid
  refine ⟨a*u+b,D,⟨ok,by rw [size]; exact h.large,?_,?_⟩,size⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [← rep]
    exact mem_image.mpr ⟨z+u,h.inside _ hz,by ring⟩
  · have eq := congrArg (Finset.image (fun x => a*x)) h.cycle
    rw [image_image] at eq
    unfold D
    rw [image_image]
    simpa only [Function.comp_def,mul_add] using eq

lemma extra_centered (hn : 4 ≤ n) (eq : M+2 = 2^n) (even : Even n) :
    Centered (extraSet n M) 0 (evenCycle (n-1) M) ∧ (evenCycle (n-1) M).card = n-1 := by
  have valid := (extra_data hn eq even).2.2.1
  have wrap : M+2 = 2^(n-1+1) := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have strict := binary_strict_large (by omega : 3 ≤ n)
    (show M+2^1 = 2^n by simpa) (by simpa using (by omega : 2 ≤ n))
  have size := evenCycle_card strict.le
  refine ⟨⟨valid,by rw [size]; omega,?_,evenCycle_stable wrap (by omega)⟩,size⟩
  intro z hz
  rw [add_zero]
  exact mem_insert_of_mem hz

lemma from_binary (hn : 3 ≤ n) (eq : M+2^j = 2^n) (small : 2^j ≤ n)
    (aff : AffineEquivalent (binaryCoins n M) A) :
    ∃ c C, Centered A c C ∧ C.card = n-j := by
  obtain ⟨c,C,cycle,card⟩ := (binary_centered hn eq small).transport aff
  exact ⟨c,C,cycle,card.trans (suffix_card eq small)⟩

lemma from_forms (hn : 3 ≤ n) (pos : 0 < M) (eq : M+2^j = 2^n)
    (small : 2^j ≤ n) (scope : 6 ≤ n ∨ M = threshold n)
    (size : A.card = n) (hv : Valid A) :
    ∃ c C, Centered A c C ∧ C.card = n-j := by
  rcases scope with large | opt
  · rcases (orbit_cases large pos eq small).mp ⟨size,hv⟩ with aff | ⟨⟨rfl,even⟩,aff⟩
    · exact from_binary hn eq small aff
    obtain ⟨extra,card⟩ := extra_centered (by omega : 4 ≤ n) (by simpa : M+2 = 2^n) even
    obtain ⟨c,C,hC,hsize⟩ := extra.transport aff
    exact ⟨c,C,hC,hsize.trans card⟩
  · exact from_binary hn eq small ((optimal_iff (by omega) opt).mp ⟨size,hv⟩)

theorem one_center (hn : 3 ≤ n) (pos : 0 < M) (eq : M+2^j = 2^n)
    (small : 2^j ≤ n) (scope : 6 ≤ n ∨ M = threshold n)
    (size : A.card = n) (hv : Valid A) :
    ∃ c C, Centered A c C ∧ C.card = n-j ∧
      ∀ v D, Centered A v D → v = c ∧ D = C := by
  let _ : NeZero M := ⟨pos.ne'⟩
  obtain ⟨c,C,hC,card⟩ := from_forms hn pos eq small scope size hv
  have form : M = 2^j*(2^C.card-1) := by rw [card]; exact pair_modulus eq (deficit_lt small)
  refine ⟨c,C,hC,card,?_⟩
  intro v D hp
  obtain ⟨hc,he⟩ := maximal_unique hC form hp
  exact ⟨hc.symm,he.symm⟩

end
#print axioms one_center
end FormalOptimum
