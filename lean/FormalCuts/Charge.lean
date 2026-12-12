import FormalCuts.Capacity

namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

def stamped (m : Σ _ : Finset G, G) := stamp m.1 m.2

def charge (A : Finset G) (a : G) (z : G × ℕ) : ℝ :=
  if Used A a z then 0 else ((pivots A z).card : ℝ)⁻¹

lemma charge_nonneg (A : Finset G) (a : G) (z : G × ℕ) : 0 ≤ charge A a z := by
  unfold charge
  split_ifs <;> positivity

lemma charge_at (hv : UniqueSums A) (a : G) (hz : z ∈ stamps A) :
    (∑ m ∈ marks A with stamped m = z, charge A a (stamped m)) =
      if ¬ Used A a z then (1:ℝ) else 0 := by
  have hmap : ((marks A).filter (fun m => stamped m = z)).image (fun m => m.2) = pivots A z := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨S,b⟩,hm,rfl⟩ := mem_image.mp hx
      obtain ⟨hp,he⟩ := mem_filter.mp hm
      obtain ⟨hs,hb⟩ := mem_sigma.mp hp
      exact mem_filter.mpr ⟨mem_powerset.mp hs hb,S,mem_powerset.mp hs,hb,he⟩
    · intro hx
      obtain ⟨_,S,hs,hb,e⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨⟨S,x⟩,mem_filter.mpr
        ⟨mem_sigma.mpr ⟨mem_powerset.mpr hs,hb⟩,e⟩,rfl⟩
  have inj : Set.InjOn (fun m : Σ _ : Finset G, G => m.2)
      ↑((marks A).filter (fun m => stamped m = z)) := by
    rintro ⟨S,b⟩ hs ⟨T,c⟩ ht hbc
    change b = c at hbc
    subst c
    obtain ⟨hs,he⟩ := mem_filter.mp hs
    obtain ⟨ht,hf⟩ := mem_filter.mp ht
    have e : wordVal S.val + (b,1) = wordVal T.val + (b,1) := he.trans hf.symm
    rw [same_subset (S:=S) (T:=T) hv (mem_powerset.mp (mem_sigma.mp hs).1)
      (mem_powerset.mp (mem_sigma.mp ht).1) (add_right_cancel e)]
  have card := (card_image_of_injOn inj).symm.trans (congrArg Finset.card hmap)
  calc
    _ = ∑ _m ∈ marks A with stamped _m = z, charge A a z := by
      exact sum_congr rfl fun _ hm => congrArg (charge A a) (mem_filter.mp hm).2
    _ = _ := by
      rw [sum_const,card,nsmul_eq_mul,charge]
      by_cases h : Used A a z
      · simp [h]
      · have cp : 0 < (pivots A z).card := by
          obtain ⟨S,hs,b,hb,rfl⟩ := mem_stamps.mp hz
          exact card_pos.mpr ⟨b, pivot_self hs hb⟩
        have np : ((pivots A z).card : ℝ) ≠ 0 := by positivity
        simp [h,np]

theorem charge_count (hv : UniqueSums A) (a : G) :
    (∑ S ∈ A.powerset, ∑ b ∈ S, charge A a (stamp S b)) = (unusedStamps A a).card := by
  calc
    _ = ∑ m ∈ marks A, charge A a (stamped m) := by
      rw [marks, sum_sigma]
      rfl
    _ = ∑ z ∈ stamps A, ∑ m ∈ marks A with stamped m = z, charge A a (stamped m) := by
      symm
      exact sum_fiberwise_of_maps_to (g:=stamped)
        (fun m hm => mem_image.mpr ⟨m,hm,rfl⟩) (fun m => charge A a (stamped m))
    _ = ∑ z ∈ stamps A, if ¬ Used A a z then (1:ℝ) else 0 :=
      sum_congr rfl fun _ hz => charge_at hv a hz
    _ = _ := by rw [← sum_filter,unusedStamps]; simp

end
#print axioms charge_count
end FormalCuts
