import FormalRows.Opposite
import FormalRows.Six

/-!
For a fixed core row X - Y a compatible assignment must omit a positive
of that row and contain a negative. This module turns any verified list
of such assignments into an upper bound for the original total.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*}

def Meets (s : Finset ι) (P Q : ι → Finset α) (X Y : Finset α) : Prop :=
  ∀ i ∈ s, (¬ Disjoint X (Q i)) ∧ (¬ Disjoint Y (P i))

def Test (T X Y : Finset α) : Prop := ¬ X ⊆ T ∧ ¬ Disjoint Y T

variable [DecidableEq α] {s : Finset ι} {P Q : ι → Finset α} {C T X Y : Finset α}
variable {V : Finset (Finset α)} {i : ι}

def Cover (s : Finset ι) (P Q : ι → Finset α) (C : Finset α)
    (V : Finset (Finset α)) : Prop :=
  ∀ T ⊆ C, ∀ i ∈ s, Matches C T (P i) (Q i) → T ∈ V

omit [DecidableEq α] in
theorem Meets.symm (h : Meets s P Q X Y) : Meets s Q P Y X :=
  fun i hi => (h i hi).symm

theorem Meets.test (h : Meets s P Q X Y) (sub : Y ⊆ C)
    (hi : i ∈ s) (mat : Matches C T (P i) (Q i)) : Test T X Y := by
  obtain ⟨x,hx,xq⟩ := not_disjoint_iff.mp (h i hi).1
  obtain ⟨y,hy,yp⟩ := not_disjoint_iff.mp (h i hi).2
  exact ⟨fun no => disjoint_left.mp mat.2 xq (no hx),
    not_disjoint_iff.mpr ⟨y,hy,mat.1 (mem_inter.mpr ⟨yp,sub hy⟩)⟩⟩

theorem Cover.sum (h : Cover s P Q C V) (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) :
    2^C.card * total s P Q ≤ ∑ T ∈ V, localMass s P Q C T := by
  rw [← cube_split hd C]
  let W := C.powerset ∪ V
  have one : ∑ T ∈ C.powerset, localMass s P Q C T ≤ ∑ T ∈ W, localMass s P Q C T :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => localMass_nonneg _ _ _ _ _)
  apply le_trans one
  apply le_of_eq
  symm
  apply sum_subset subset_union_right
  intro T ht no
  apply localMass_zero
  intro i hi mat
  exact no (h T (mem_powerset.mp ((mem_union.mp ht).resolve_right no)) i hi mat)

theorem sum_cons_le {β : Type*} [DecidableEq β] (y : β) (Y : Finset β)
    {f : β → ℚ} (nonneg : ∀ x, 0 ≤ f x) {b : ℚ} (h : ∑ x ∈ Y, f x ≤ b) :
    ∑ x ∈ insert y Y, f x ≤ f y + b := by
  by_cases mem : y ∈ Y
  · rw [insert_eq_of_mem mem]
    exact h.trans (le_add_of_nonneg_left (nonneg y))
  · rw [sum_insert mem]
    exact add_le_add_right h _

theorem card_cons_le {β : Type*} [DecidableEq β] (y : β) (Y : Finset β)
    {n : ℕ} (h : Y.card ≤ n) : (insert y Y).card ≤ n+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right h _)

theorem eq4 {a b c d : α} {T : Finset α} (sub : T ⊆ {a,b,c,d}) (S : Finset α) :
    T = S ↔ S ⊆ {a,b,c,d} ∧
      (a ∈ T ↔ a ∈ S) ∧ (b ∈ T ↔ b ∈ S) ∧ (c ∈ T ↔ c ∈ S) ∧ (d ∈ T ↔ d ∈ S) := by
  constructor
  · rintro rfl
    simp [sub]
  · rintro ⟨ss,ha,hb,hc,hd⟩
    ext x
    have := @sub x
    have := @ss x
    simp only [mem_insert, mem_singleton] at *
    grind only

theorem eq5 {a b c d e : α} {T : Finset α} (sub : T ⊆ {a,b,c,d,e}) (S : Finset α) :
    T = S ↔ S ⊆ {a,b,c,d,e} ∧
      (a ∈ T ↔ a ∈ S) ∧ (b ∈ T ↔ b ∈ S) ∧ (c ∈ T ↔ c ∈ S) ∧ (d ∈ T ↔ d ∈ S) ∧ (e ∈ T ↔ e ∈ S) := by
  constructor
  · rintro rfl
    simp [sub]
  · rintro ⟨ss,ha,hb,hc,hd,he⟩
    ext x
    have := @sub x
    have := @ss x
    simp only [mem_insert, mem_singleton] at *
    grind only

theorem eq6 {a b c d e f : α} {T : Finset α} (sub : T ⊆ {a,b,c,d,e,f}) (S : Finset α) :
    T = S ↔ S ⊆ {a,b,c,d,e,f} ∧
      (a ∈ T ↔ a ∈ S) ∧ (b ∈ T ↔ b ∈ S) ∧ (c ∈ T ↔ c ∈ S) ∧ (d ∈ T ↔ d ∈ S) ∧ (e ∈ T ↔ e ∈ S) ∧ (f ∈ T ↔ f ∈ S) := by
  constructor
  · rintro rfl
    simp [sub]
  · rintro ⟨ss,ha,hb,hc,hd,he,hf⟩
    ext x
    have := @sub x
    have := @ss x
    simp only [mem_insert, mem_singleton] at *
    grind only

end
end Research.Modulus.SignedRows
