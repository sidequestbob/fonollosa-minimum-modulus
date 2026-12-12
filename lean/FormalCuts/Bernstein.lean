import FormalCuts.Prices

/-! Exact dyadic subdivision, with integer coefficients in the basis
   z^i (1-z)^(d-i). Each child is scaled by 2^d to avoid division. -/
namespace FormalCuts

variable {X : Type}

noncomputable def step (r : Bool) (z : ℝ) : ℝ := if r then (1+z)/2 else z/2

theorem cover {z : ℝ} (h : 0 ≤ z) (h' : z ≤ 1) :
    ∃ r : Bool, ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ z = step r w := by
  by_cases h0 : z ≤ 1/2
  · exact ⟨false, 2*z, by linarith, by linarith, by simp [step]⟩
  · exact ⟨true, 2*z-1, by linarith, by linarith, by simp [step]⟩

set_option maxHeartbeats 1500000

abbrev C3 (X : Type) := X × X × X × X

def lift3 (f : X → X) (p : C3 X) : C3 X :=
    (f p.1,
      f p.2.1,
      f p.2.2.1,
      f p.2.2.2)

def check3 (positive : X → Bool) (p : C3 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2

def half3 [AddCommMonoid X] (r : Bool) (p : C3 X) : C3 X :=
  if r then
    (p.1 + p.2.1 + p.2.2.1 + p.2.2.2,
      (2 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1 + (6 : ℕ) • p.2.2.2,
      (4 : ℕ) • p.2.2.1 + (12 : ℕ) • p.2.2.2,
      (8 : ℕ) • p.2.2.2)
  else
    ((8 : ℕ) • p.1,
      (12 : ℕ) • p.1 + (4 : ℕ) • p.2.1,
      (6 : ℕ) • p.1 + (4 : ℕ) • p.2.1 + (2 : ℕ) • p.2.2.1,
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2)

noncomputable def ev3 [AddCommMonoid X] (g : X →+ ℝ) (z : ℝ) : C3 X →+ ℝ where
  toFun p :=
    g p.1 * (1-z)^3 +
    g p.2.1 * z^1 * (1-z)^2 +
    g p.2.2.1 * z^2 * (1-z)^1 +
    g p.2.2.2 * z^3
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

section
variable [AddCommMonoid X]

theorem ev3_check {positive : X → Bool} {g : X →+ ℝ}
    (h : ∀ a, positive a = true → 0 ≤ g a)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (p : C3 X) (hp : check3 positive p = true) :
    0 ≤ ev3 g z p := by
  simp only [check3, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  have hq0 := h _ h0
  have hq1 := h _ h1
  have hq2 := h _ h2
  have hq3 := h _ h3
  have : 0 ≤ 1-z := sub_nonneg.mpr hz'
  simp only [ev3, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  positivity

theorem ev3_lift (g g' : X →+ ℝ) (f : X → X) (k z : ℝ)
    (h : ∀ a, g (f a) = k * g' a) (p : C3 X) :
    ev3 g z (lift3 f p) = k * ev3 g' z p := by
  simp only [lift3, ev3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  ring

theorem ev3_half (g : X →+ ℝ) (z : ℝ) (r : Bool) (p : C3 X) :
    ev3 g z (half3 r p) = 8 * ev3 g (step r z) p := by
  cases r <;>
    simp only [ev3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, half3, step, map_add,
      Bool.false_eq_true, if_true, if_false, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] <;>
    ring
end


abbrev C4 (X : Type) := X × X × X × X × X

def lift4 (f : X → X) (p : C4 X) : C4 X :=
    (f p.1,
      f p.2.1,
      f p.2.2.1,
      f p.2.2.2.1,
      f p.2.2.2.2)

def check4 (positive : X → Bool) (p : C4 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2.1 && positive p.2.2.2.2

def half4 [AddCommMonoid X] (r : Bool) (p : C4 X) : C4 X :=
  if r then
    (p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2,
      (2 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1 + (6 : ℕ) • p.2.2.2.1 + (8 : ℕ) • p.2.2.2.2,
      (4 : ℕ) • p.2.2.1 + (12 : ℕ) • p.2.2.2.1 + (24 : ℕ) • p.2.2.2.2,
      (8 : ℕ) • p.2.2.2.1 + (32 : ℕ) • p.2.2.2.2,
      (16 : ℕ) • p.2.2.2.2)
  else
    ((16 : ℕ) • p.1,
      (32 : ℕ) • p.1 + (8 : ℕ) • p.2.1,
      (24 : ℕ) • p.1 + (12 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1,
      (8 : ℕ) • p.1 + (6 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1 + (2 : ℕ) • p.2.2.2.1,
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2)

noncomputable def ev4 [AddCommMonoid X] (g : X →+ ℝ) (z : ℝ) : C4 X →+ ℝ where
  toFun p :=
    g p.1 * (1-z)^4 +
    g p.2.1 * z^1 * (1-z)^3 +
    g p.2.2.1 * z^2 * (1-z)^2 +
    g p.2.2.2.1 * z^3 * (1-z)^1 +
    g p.2.2.2.2 * z^4
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

section
variable [AddCommMonoid X]

theorem ev4_check {positive : X → Bool} {g : X →+ ℝ}
    (h : ∀ a, positive a = true → 0 ≤ g a)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (p : C4 X) (hp : check4 positive p = true) :
    0 ≤ ev4 g z p := by
  simp only [check4, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  have hq0 := h _ h0
  have hq1 := h _ h1
  have hq2 := h _ h2
  have hq3 := h _ h3
  have hq4 := h _ h4
  have : 0 ≤ 1-z := sub_nonneg.mpr hz'
  simp only [ev4, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  positivity

theorem ev4_lift (g g' : X →+ ℝ) (f : X → X) (k z : ℝ)
    (h : ∀ a, g (f a) = k * g' a) (p : C4 X) :
    ev4 g z (lift4 f p) = k * ev4 g' z p := by
  simp only [lift4, ev4, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  ring

theorem ev4_half (g : X →+ ℝ) (z : ℝ) (r : Bool) (p : C4 X) :
    ev4 g z (half4 r p) = 16 * ev4 g (step r z) p := by
  cases r <;>
    simp only [ev4, AddMonoidHom.coe_mk, ZeroHom.coe_mk, half4, step, map_add,
      Bool.false_eq_true, if_true, if_false, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] <;>
    ring
end


abbrev C5 (X : Type) := X × X × X × X × X × X

def lift5 (f : X → X) (p : C5 X) : C5 X :=
    (f p.1,
      f p.2.1,
      f p.2.2.1,
      f p.2.2.2.1,
      f p.2.2.2.2.1,
      f p.2.2.2.2.2)

def check5 (positive : X → Bool) (p : C5 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2.1 && positive p.2.2.2.2.1 && positive p.2.2.2.2.2

def half5 [AddCommMonoid X] (r : Bool) (p : C5 X) : C5 X :=
  if r then
    (p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2,
      (2 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1 + (6 : ℕ) • p.2.2.2.1 + (8 : ℕ) • p.2.2.2.2.1 + (10 : ℕ) • p.2.2.2.2.2,
      (4 : ℕ) • p.2.2.1 + (12 : ℕ) • p.2.2.2.1 + (24 : ℕ) • p.2.2.2.2.1 + (40 : ℕ) • p.2.2.2.2.2,
      (8 : ℕ) • p.2.2.2.1 + (32 : ℕ) • p.2.2.2.2.1 + (80 : ℕ) • p.2.2.2.2.2,
      (16 : ℕ) • p.2.2.2.2.1 + (80 : ℕ) • p.2.2.2.2.2,
      (32 : ℕ) • p.2.2.2.2.2)
  else
    ((32 : ℕ) • p.1,
      (80 : ℕ) • p.1 + (16 : ℕ) • p.2.1,
      (80 : ℕ) • p.1 + (32 : ℕ) • p.2.1 + (8 : ℕ) • p.2.2.1,
      (40 : ℕ) • p.1 + (24 : ℕ) • p.2.1 + (12 : ℕ) • p.2.2.1 + (4 : ℕ) • p.2.2.2.1,
      (10 : ℕ) • p.1 + (8 : ℕ) • p.2.1 + (6 : ℕ) • p.2.2.1 + (4 : ℕ) • p.2.2.2.1 + (2 : ℕ) • p.2.2.2.2.1,
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2)

noncomputable def ev5 [AddCommMonoid X] (g : X →+ ℝ) (z : ℝ) : C5 X →+ ℝ where
  toFun p :=
    g p.1 * (1-z)^5 +
    g p.2.1 * z^1 * (1-z)^4 +
    g p.2.2.1 * z^2 * (1-z)^3 +
    g p.2.2.2.1 * z^3 * (1-z)^2 +
    g p.2.2.2.2.1 * z^4 * (1-z)^1 +
    g p.2.2.2.2.2 * z^5
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

section
variable [AddCommMonoid X]

theorem ev5_check {positive : X → Bool} {g : X →+ ℝ}
    (h : ∀ a, positive a = true → 0 ≤ g a)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (p : C5 X) (hp : check5 positive p = true) :
    0 ≤ ev5 g z p := by
  simp only [check5, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  have hq0 := h _ h0
  have hq1 := h _ h1
  have hq2 := h _ h2
  have hq3 := h _ h3
  have hq4 := h _ h4
  have hq5 := h _ h5
  have : 0 ≤ 1-z := sub_nonneg.mpr hz'
  simp only [ev5, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  positivity

theorem ev5_lift (g g' : X →+ ℝ) (f : X → X) (k z : ℝ)
    (h : ∀ a, g (f a) = k * g' a) (p : C5 X) :
    ev5 g z (lift5 f p) = k * ev5 g' z p := by
  simp only [lift5, ev5, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  ring

theorem ev5_half (g : X →+ ℝ) (z : ℝ) (r : Bool) (p : C5 X) :
    ev5 g z (half5 r p) = 32 * ev5 g (step r z) p := by
  cases r <;>
    simp only [ev5, AddMonoidHom.coe_mk, ZeroHom.coe_mk, half5, step, map_add,
      Bool.false_eq_true, if_true, if_false, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] <;>
    ring
end


abbrev C6 (X : Type) := X × X × X × X × X × X × X

def lift6 (f : X → X) (p : C6 X) : C6 X :=
    (f p.1,
      f p.2.1,
      f p.2.2.1,
      f p.2.2.2.1,
      f p.2.2.2.2.1,
      f p.2.2.2.2.2.1,
      f p.2.2.2.2.2.2)

def check6 (positive : X → Bool) (p : C6 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2.1 && positive p.2.2.2.2.1 && positive p.2.2.2.2.2.1 && positive p.2.2.2.2.2.2

def half6 [AddCommMonoid X] (r : Bool) (p : C6 X) : C6 X :=
  if r then
    (p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + p.2.2.2.2.2.2,
      (2 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1 + (6 : ℕ) • p.2.2.2.1 + (8 : ℕ) • p.2.2.2.2.1 + (10 : ℕ) • p.2.2.2.2.2.1 + (12 : ℕ) • p.2.2.2.2.2.2,
      (4 : ℕ) • p.2.2.1 + (12 : ℕ) • p.2.2.2.1 + (24 : ℕ) • p.2.2.2.2.1 + (40 : ℕ) • p.2.2.2.2.2.1 + (60 : ℕ) • p.2.2.2.2.2.2,
      (8 : ℕ) • p.2.2.2.1 + (32 : ℕ) • p.2.2.2.2.1 + (80 : ℕ) • p.2.2.2.2.2.1 + (160 : ℕ) • p.2.2.2.2.2.2,
      (16 : ℕ) • p.2.2.2.2.1 + (80 : ℕ) • p.2.2.2.2.2.1 + (240 : ℕ) • p.2.2.2.2.2.2,
      (32 : ℕ) • p.2.2.2.2.2.1 + (192 : ℕ) • p.2.2.2.2.2.2,
      (64 : ℕ) • p.2.2.2.2.2.2)
  else
    ((64 : ℕ) • p.1,
      (192 : ℕ) • p.1 + (32 : ℕ) • p.2.1,
      (240 : ℕ) • p.1 + (80 : ℕ) • p.2.1 + (16 : ℕ) • p.2.2.1,
      (160 : ℕ) • p.1 + (80 : ℕ) • p.2.1 + (32 : ℕ) • p.2.2.1 + (8 : ℕ) • p.2.2.2.1,
      (60 : ℕ) • p.1 + (40 : ℕ) • p.2.1 + (24 : ℕ) • p.2.2.1 + (12 : ℕ) • p.2.2.2.1 + (4 : ℕ) • p.2.2.2.2.1,
      (12 : ℕ) • p.1 + (10 : ℕ) • p.2.1 + (8 : ℕ) • p.2.2.1 + (6 : ℕ) • p.2.2.2.1 + (4 : ℕ) • p.2.2.2.2.1 + (2 : ℕ) • p.2.2.2.2.2.1,
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + p.2.2.2.2.2.2)

noncomputable def ev6 [AddCommMonoid X] (g : X →+ ℝ) (z : ℝ) : C6 X →+ ℝ where
  toFun p :=
    g p.1 * (1-z)^6 +
    g p.2.1 * z^1 * (1-z)^5 +
    g p.2.2.1 * z^2 * (1-z)^4 +
    g p.2.2.2.1 * z^3 * (1-z)^3 +
    g p.2.2.2.2.1 * z^4 * (1-z)^2 +
    g p.2.2.2.2.2.1 * z^5 * (1-z)^1 +
    g p.2.2.2.2.2.2 * z^6
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

section
variable [AddCommMonoid X]

theorem ev6_check {positive : X → Bool} {g : X →+ ℝ}
    (h : ∀ a, positive a = true → 0 ≤ g a)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (p : C6 X) (hp : check6 positive p = true) :
    0 ≤ ev6 g z p := by
  simp only [check6, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  have hq0 := h _ h0
  have hq1 := h _ h1
  have hq2 := h _ h2
  have hq3 := h _ h3
  have hq4 := h _ h4
  have hq5 := h _ h5
  have hq6 := h _ h6
  have : 0 ≤ 1-z := sub_nonneg.mpr hz'
  simp only [ev6, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  positivity

theorem ev6_lift (g g' : X →+ ℝ) (f : X → X) (k z : ℝ)
    (h : ∀ a, g (f a) = k * g' a) (p : C6 X) :
    ev6 g z (lift6 f p) = k * ev6 g' z p := by
  simp only [lift6, ev6, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  ring

theorem ev6_half (g : X →+ ℝ) (z : ℝ) (r : Bool) (p : C6 X) :
    ev6 g z (half6 r p) = 64 * ev6 g (step r z) p := by
  cases r <;>
    simp only [ev6, AddMonoidHom.coe_mk, ZeroHom.coe_mk, half6, step, map_add,
      Bool.false_eq_true, if_true, if_false, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] <;>
    ring
end

end FormalCuts
