import FormalCuts.Aggregate

/-! Count the cuts carrying two prescribed, disjoint signs. -/
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A S P Q : Finset G} {a b : G}

def onPair (A : Finset G) (b a : G) :=
  A.powerset.filter (fun S => b ∈ S ∧ a ∉ S)

lemma sumCuts_by_pair (A : Finset G) (f : Finset G → G → G → ℝ) :
    sumCuts A f = ∑ b ∈ A, ∑ a ∈ A.erase b, ∑ S ∈ onPair A b a, f S b a := by
  let g (S : Finset G) (b a : G) := if b ∈ S ∧ a ∉ S then f S b a else 0
  have swap (S : Finset G) (hs : S ⊆ A) :
      ∑ b ∈ S, ∑ a ∈ A\S, f S b a = ∑ b ∈ A, ∑ a ∈ A.erase b, g S b a := by
    symm
    calc
      _ = ∑ b ∈ A with b ∈ S, ∑ a ∈ A.erase b, g S b a := by
        rw [sum_filter]
        refine sum_congr rfl fun b _ => ?_
        by_cases h : b ∈ S <;> simp [h,g]
      _ = _ := by
        have h : A.filter (fun b => b ∈ S) = S := by
          ext x; exact mem_filter.trans (and_iff_right_of_imp fun h => hs h)
        rw [h]
        refine sum_congr rfl fun b hb => ?_
        have e : (A.erase b).filter (fun a => a ∉ S) = A\S := by
          ext x
          simp only [mem_sdiff,mem_filter,mem_erase]
          exact ⟨fun h => ⟨h.1.2,h.2⟩,
            fun h => ⟨⟨fun xeq => h.2 (xeq.symm ▸ hb),h.1⟩,h.2⟩⟩
        rw [← e,sum_filter]
        simp only [g,hb,true_and]
  calc
    _ = ∑ S ∈ A.powerset, ∑ b ∈ A, ∑ a ∈ A.erase b, g S b a :=
      sum_congr rfl fun S h => swap S (mem_powerset.mp h)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      simp only [onPair, sum_filter,g]

def cylinder (A P Q : Finset G) :=
  A.powerset.filter (fun S => P ⊆ S ∧ Disjoint S Q)

theorem cylinder_card (hp : P ⊆ A) (hq : Q ⊆ A) (hd : Disjoint P Q) :
    (cylinder A P Q).card = 2^(A.card-(P.card+Q.card)) := by
  calc
    _ = (A\(P∪Q)).powerset.card := by
      refine card_bij' (fun S _ => S\P) (fun U _ => U∪P) ?_ ?_ ?_ ?_
      · intro S hs
        obtain ⟨hs,hp',hd'⟩ := mem_filter.mp hs
        refine mem_powerset.mpr ?_
        intro x hx
        obtain ⟨hx,hp''⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨mem_powerset.mp hs hx, fun hm =>
          (mem_union.mp hm).elim hp'' (disjoint_left.mp hd' hx)⟩
      · intro U hu
        have h := mem_powerset.mp hu
        refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (h.trans sdiff_subset) hp),
          subset_union_right, disjoint_left.mpr ?_⟩
        intro x hx xq
        exact (mem_union.mp hx).elim (fun k => (mem_sdiff.mp (h k)).2 (mem_union_right P xq))
          (fun k => disjoint_left.mp hd k xq)
      · intro S hs
        exact sdiff_union_of_subset (mem_filter.mp hs).2.1
      · intro U hu
        have h := mem_powerset.mp hu
        ext x
        rw [mem_sdiff,mem_union]
        exact ⟨fun h => h.1.resolve_right h.2, fun hx =>
          ⟨.inl hx,fun xp => (mem_sdiff.mp (h hx)).2 (mem_union_left Q xp)⟩⟩
    _ = _ := by
      rw [card_powerset, card_sdiff_of_subset (union_subset hp hq), card_union_of_disjoint hd]

lemma cylinder_onPair (A P Q : Finset G) (b a : G) :
    (onPair A b a).filter (fun S => P ⊆ S ∧ Disjoint S Q) = cylinder A (insert b P) (insert a Q) := by
  ext S
  simp only [onPair, cylinder, mem_filter, insert_subset_iff, disjoint_insert_right]
  tauto

end
end FormalCuts
