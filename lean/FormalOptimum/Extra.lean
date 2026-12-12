import FormalOptimum.Cycles
import FormalOptimum.Majority
import FormalReduction.Generators

/-! At the exceptional modulus the cycle has n−1 distinct rotations. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}


variable {h r : ℕ}

def extraSet (n M : ℕ) :=
  insert ((M/2 : ℕ) : ZMod M) (evenCycle (n-1) M)

lemma extra_form (h r : ℕ) :
    extraSet (r+1) (2*h) = insert (h : ZMod (2*h)) (evenCycle r (2*h)) := by
  simp [extraSet]

lemma extra_facts (hr : 3 ≤ r) (eq : h+1 = 2^r) :
    (extraSet (r+1) (2*h)).card = r+1 ∧ DoubleInj (extraSet (r+1) (2*h)) ∧
    (Valid (extraSet (r+1) (2*h)) ↔ Even (r+1)) := by
  rw [extra_form]
  have low := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  let _ : NeZero h := ⟨by omega⟩
  have large : 2^r < 2*h := by omega
  have wrap : 2*h+2 = 2^(r+1) := by rw [pow_succ]; omega
  have stable := evenCycle_stable wrap (by omega)
  have miss := involution_outside_stable stable (half_add_half h) half_ne_zero
  have nz : 0 ∉ evenCycle r (2*h) := by
    intro mem
    obtain ⟨i,hi,e⟩ := mem_evenCycle.mp mem
    have val := power_label_val (show 2^((r+1)-1) < 2*h by simpa) (Nat.succ_lt_succ hi)
    rw [e,ZMod.val_zero] at val
    have : 0 < 2^(i+1) := by positivity
    omega
  exact ⟨by rw [card_insert_of_notMem miss,evenCycle_card large.le],
    insert_stable_inj (half_add_half h) stable nz,even_exception_valid_iff eq hr⟩

lemma even_unit_inj [NeZero h] {a b : ZMod (2*h)} (ha : IsUnit a) (hb : IsUnit b)
    (hr : 1 ≤ r) (eq : h+1 = 2^r) (same : a*2 = b*2) : a = b := by
  have wrap : (h : ZMod (2*h))+1 = 2^r := by
    simpa using congrArg (fun x : ℕ => (x : ZMod (2*h))) eq
  have e : a*((h : ZMod (2*h))+1) = b*((h : ZMod (2*h))+1) := by
    rw [wrap,show (2 : ZMod (2*h))^r = 2*2^(r-1) by rw [← pow_succ',Nat.sub_add_cancel hr],
      ← mul_assoc,same,mul_assoc]
  rw [mul_add,mul_add,mul_one,mul_one,unit_fixes_half ha,unit_fixes_half hb] at e
  exact add_left_cancel e

lemma lift_rotation [NeZero h] (hr : 1 ≤ r) (eq : h+1 = 2^r)
    (i : ℕ) : ∃ a : ZMod (2*h), IsUnit a ∧ ∀ x ∈ evenCycle r (2*h), a*x = 2^i*x := by
  have unit := (unit_two eq hr).pow i
  obtain ⟨a,hu,proj⟩ := exists_unit_lift (dvd_mul_left h 2) unit
  have same : foldMap h a = foldMap h (2^i) := by rw [map_pow,map_ofNat]; exact proj
  have dbl : a*2 = 2^i*2 := by rw [mul_two,mul_two]; exact (foldMap_eq_iff ..).mp same
  refine ⟨a,hu,?_⟩
  intro x hx
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  rw [← mul_assoc,dbl,mul_assoc]

lemma extra_stab_size (hr : 3 ≤ r) (eq : h+1 = 2^r) (parity : Even (r+1)) :
    Nat.card (Stab (extraSet (r+1) (2*h))) = r := by
  have low := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  let _ : NeZero h := ⟨by omega⟩
  let A := extraSet (r+1) (2*h)
  let C := evenCycle r (2*h)
  have full : A = insert (h : ZMod (2*h)) C := extra_form h r
  have sub : C ⊆ A := full ▸ subset_insert _ _
  have small : C.card = r := evenCycle_card (by omega)
  have wrap : 2*h+2 = 2^(r+1) := by rw [pow_succ]; omega
  have stable := evenCycle_stable wrap (by omega)
  have ok : Valid A := (extra_facts hr eq).2.2.mpr parity
  have size : A.card = r+1 := (extra_facts hr eq).1
  have major : A.card + 2 ≤ 2*C.card := by omega
  have first : (2 : ZMod (2*h)) ∈ C := mem_evenCycle.mpr ⟨0,by omega,pow_one _⟩
  have miss := involution_outside_stable stable (half_add_half h) half_ne_zero
  have zero (p : Stab A) : p.val.2 = 0 :=
    center_rigid ok sub major stable p.val.1.isUnit p.property
  have hits (p : Stab A) : p.val.1.val*2 ∈ C := by
    have mem : p.val.1.val*2 + p.val.2 ∈ A :=
      p.property.subset (mem_image_of_mem (fun x => p.val.1.val*x+p.val.2) (sub first))
    rw [zero p,add_zero] at mem
    rcases mem_insert.mp (full.subset mem) with e | e
    · have value := p.val.1.isUnit.mul_right_injective
        (e.trans (unit_fixes_half p.val.1.isUnit).symm)
      exact (miss (value ▸ first)).elim
    · exact e
  let key : Stab A → C := fun p => ⟨_,hits p⟩
  have inj : Function.Injective key := by
    intro p q e
    have equal := even_unit_inj p.val.1.isUnit q.val.1.isUnit (by omega) eq
      (congrArg Subtype.val e)
    exact Subtype.ext (Prod.ext (Units.ext equal) ((zero p).trans (zero q).symm))
  have onto : Function.Surjective key := by
    rintro ⟨x,hx⟩
    obtain ⟨i,_,rfl⟩ := mem_evenCycle.mp hx
    obtain ⟨a,ha,rot⟩ := lift_rotation (by omega) eq i
    let p : Params (2*h) := (ha.unit,0)
    have closed (x) (hx : x ∈ C) : x+x ∈ C :=
      stable.subset (mem_image_of_mem (fun x => x+x) hx)
    have fix : act p A = A := by
      change A.image (fun x => a*x+0) = A
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        rw [add_zero]
        rw [full] at hy
        rcases mem_insert.mp hy with rfl | hy
        · rw [unit_fixes_half ha,full]
          exact mem_insert_self _ _
        · rw [rot _ hy]
          exact sub (closed_mul closed hy i)
      · rw [card_image_of_injective _ (affine_injective ha 0)]
    refine ⟨⟨p,fix⟩,Subtype.ext ?_⟩
    change a*2 = 2^(i+1)
    rw [rot _ first,pow_succ]
  exact (Nat.card_congr (Equiv.ofBijective key ⟨inj,onto⟩)).trans
    (by rw [Nat.card_eq_fintype_card,Fintype.card_coe,small])

end
#print axioms extra_stab_size
end FormalOptimum
