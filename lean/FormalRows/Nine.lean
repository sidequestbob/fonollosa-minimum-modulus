import FormalRows.Local

/-!
Summing the nine local profiles. Only one endpoint of each edge is
charged when its B-count is three. An exceptional center rules out
all such edges, so a separate parity argument pays for the center.
-/
namespace Research.Modulus.SignedRows
noncomputable section

private theorem nat_ind (p : Prop) [Decidable p] :
    ind p = ((if p then 1 else 0 : ℕ) : ℚ) := by
  by_cases hp : p <;> simp [hp]

set_option maxHeartbeats 1000000 in
theorem cycle_min {a b c d : ℕ} (a3 : a ≤ 3) (b3 : b ≤ 3) (c3 : c ≤ 3) (d3 : d ≤ 3)
    (six : a + b + c + d ≤ 6) :
    ((min a b : ℕ) : ℚ) + (min b c : ℕ) + (min c d : ℕ) + (min d a : ℕ) +
      ind (a = 3) + ind (b = 3) + ind (c = 3) + ind (d = 3) ≤ (a:ℚ) + b + c + d := by
  have raw : min a b + min b c + min c d + min d a + (if a = 3 then 1 else 0) +
      (if b = 3 then 1 else 0) + (if c = 3 then 1 else 0) + (if d = 3 then 1 else 0) ≤ a+b+c+d := by
    split_ifs <;> omega
  rw [nat_ind,nat_ind,nat_ind,nat_ind]
  exact_mod_cast raw

theorem Corner.charge {w : ℚ} {u a t : ℕ} {c : Prop} (h : Corner w a t c)
    (forced : u = 3 → a = 0 ∧ ¬c) :
    w + a + t + ind (u = 3) ≤ 5 + ind (a = 3) := by
  by_cases e : u = 3
  · obtain ⟨zero,no⟩ := forced e
    rw [ind_true e]
    linarith [h.spare zero (Or.inl no),ind_nonneg (a = 3)]
  · rw [ind_false e,add_zero]
    exact h.basic

theorem Corner.at_zero {w : ℚ} {a t : ℕ} {c : Prop} (h : Corner w a t c) (zero : a = 0) :
    w + t + ind (t ≠ 1) ≤ 5 := by
  by_cases e : t = 1
  · have b := h.basic
    rw [zero,Nat.cast_zero,ind_false (by decide : (0:ℕ) ≠ 3)] at b
    rw [ind_false (not_not.mpr e)]
    linarith
  · have b := h.spare zero (Or.inr e)
    rw [zero,Nat.cast_zero] at b
    rw [ind_true e]
    linarith

theorem Edge.at_zero {w : ℚ} {u a b : ℕ} {c d c₀ : Prop} (h : Edge w u a b c d c₀)
    (zero : a = 0) (center : c₀) :
    u ≤ 2 ∧ w + ind (u = 1) ≤ u := by
  have ne : u ≠ 3 := fun e => (h.forced e).2.2.2.2 center
  have := h.count
  have bnd := h.basic
  rw [zero,Nat.zero_min,Nat.cast_zero,ind_false ne] at bnd
  exact ⟨by omega,by linarith⟩

private theorem parity {t₁ t₂ t₃ t₄ u₁ u₂ u₃ u₄ : ℕ}
    (balance : u₁+u₂+u₃+u₄ = t₁+t₂+t₃+t₄+1)
    (a : u₁ ≤ 2) (b : u₂ ≤ 2) (c : u₃ ≤ 2) (d : u₄ ≤ 2) :
    1 ≤ ind (t₁ ≠ 1) + ind (t₂ ≠ 1) + ind (t₃ ≠ 1) + ind (t₄ ≠ 1) +
        ind (u₁ = 1) + ind (u₂ = 1) + ind (u₃ = 1) + ind (u₄ = 1) := by
  have raw : t₁ ≠ 1 ∨ t₂ ≠ 1 ∨ t₃ ≠ 1 ∨ t₄ ≠ 1 ∨ u₁ = 1 ∨ u₂ = 1 ∨ u₃ = 1 ∨ u₄ = 1 := by omega
  have a1 := ind_nonneg (t₁ ≠ 1)
  have a2 := ind_nonneg (t₂ ≠ 1)
  have a3 := ind_nonneg (t₃ ≠ 1)
  have a4 := ind_nonneg (t₄ ≠ 1)
  have b1 := ind_nonneg (u₁ = 1)
  have b2 := ind_nonneg (u₂ = 1)
  have b3 := ind_nonneg (u₃ = 1)
  have b4 := ind_nonneg (u₄ = 1)
  rcases raw with e|e|e|e|e|e|e|e <;> linarith [ind_true e]

set_option maxHeartbeats 1200000 in
theorem nine_scores {a b c d t₀ t₁ t₂ t₃ t₄ u₁ u₂ u₃ u₄ : ℕ}
    {w₀ w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ : ℚ} {c₀ c₁ c₂ c₃ c₄ : Prop}
    (h₁ : Corner w₁ a t₁ c₁) (h₂ : Corner w₂ b t₂ c₂)
    (h₃ : Corner w₃ c t₃ c₃) (h₄ : Corner w₄ d t₄ c₄)
    (h₀ : Center w₀ (a+b+c+d) t₀ c₀)
    (e₁ : Edge v₁ u₁ a b c₁ c₂ c₀) (e₂ : Edge v₂ u₂ b c c₂ c₃ c₀)
    (e₃ : Edge v₃ u₃ c d c₃ c₄ c₀) (e₄ : Edge v₄ u₄ d a c₄ c₁ c₀)
    (balance : u₁+u₂+u₃+u₄ = t₁+t₂+t₃+t₄+t₀) :
    w₀+w₁+w₂+w₃+w₄+v₁+v₂+v₃+v₄ ≤ 24 := by
  have eq : (u₁:ℚ)+u₂+u₃+u₄ = (t₁:ℚ)+t₂+t₃+t₄+t₀ := by exact_mod_cast balance
  have core := h₀.basic
  by_cases ex : c₀ ∧ t₀ = 1
  · have sum := h₀.zero ex.1 ex.2
    have za : a = 0 := by omega
    have zb : b = 0 := by omega
    have zc : c = 0 := by omega
    have zd : d = 0 := by omega
    obtain ⟨A,E⟩ := e₁.at_zero za ex.1
    obtain ⟨B,F⟩ := e₂.at_zero zb ex.1
    obtain ⟨C,G⟩ := e₃.at_zero zc ex.1
    obtain ⟨D,H⟩ := e₄.at_zero zd ex.1
    rw [ex.2] at balance
    rw [ind_true ex] at core
    linarith only [eq,core,E,F,G,H,parity balance A B C D,
      h₁.at_zero za,h₂.at_zero zb,h₃.at_zero zc,h₄.at_zero zd]
  · have W := h₁.charge (u:=u₁) (fun u => ⟨(e₁.forced u).1,(e₁.forced u).2.2.1⟩)
    have X := h₂.charge (u:=u₂) (fun u => ⟨(e₂.forced u).1,(e₂.forced u).2.2.1⟩)
    have Y := h₃.charge (u:=u₃) (fun u => ⟨(e₃.forced u).1,(e₃.forced u).2.2.1⟩)
    have Z := h₄.charge (u:=u₄) (fun u => ⟨(e₄.forced u).1,(e₄.forced u).2.2.1⟩)
    have cost := cycle_min h₁.count h₂.count h₃.count h₄.count h₀.count
    rw [ind_false ex] at core
    linarith only [eq,core,cost,W,X,Y,Z,e₁.basic,e₂.basic,e₃.basic,e₄.basic,
      ind_nonneg (u₁ = 1),ind_nonneg (u₂ = 1),ind_nonneg (u₃ = 1),ind_nonneg (u₄ = 1)]

end
end Research.Modulus.SignedRows
