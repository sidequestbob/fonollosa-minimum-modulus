import FormalRows.CellB

/-!
Numerical profiles at the balanced assignments and one-sided edges.
An exceptional edge will use the spare unit of an incident corner.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

structure Corner (w : ℚ) (a t : ℕ) (c : Prop) : Prop where
  count : a ≤ 3
  basic : w + a + t ≤ 5 + ind (a = 3)
  spare : a = 0 → (¬c ∨ t ≠ 1) → w + a + t ≤ 4

structure Center (w : ℚ) (a t : ℕ) (c : Prop) : Prop where
  count : a ≤ 6
  basic : w + t ≤ 4 + ind (c ∧ t = 1)
  zero : c → t = 1 → a = 0

structure Edge (w : ℚ) (u a b : ℕ) (c d c₀ : Prop) : Prop where
  count : u ≤ 3
  basic : w ≤ (min a b : ℕ) + (u : ℚ) + ind (u = 3) - ind (u = 1)
  forced : u = 3 → a = 0 ∧ b = 0 ∧ ¬c ∧ ¬d ∧ ¬c₀

theorem Edge.symm {w : ℚ} {u a b : ℕ} {c d c₀ : Prop} (h : Edge w u a b c d c₀) :
    Edge w u b a d c c₀ where
  count := h.count
  basic := by rw [min_comm]; exact h.basic
  forced hu := by obtain ⟨r,t,f,g,k⟩ := h.forced hu; exact ⟨t,r,g,f,k⟩

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z : ZMod N}

structure Balanced (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (n : ι → ℕ) : Prop extends Cell A s P Q n where
  positive : ∀ i ∈ s, 1 ≤ (P i).card
  negative : ∀ i ∈ s, 1 ≤ (Q i).card
  top : (marksB s P Q).card ≤ 2

theorem Balanced.large (h : Balanced A s P Q n) (no : ¬ HasC s P Q)
    (b : (marksB s P Q).card = 0) : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card := by
  intro i hi
  have := h.positive i hi
  have := h.negative i hi
  have nc : ¬ ((P i).card = 1 ∧ (Q i).card = 1) := fun c => no ⟨i,hi,c⟩
  have nb : (P i).card + (Q i).card ≠ 3 := by
    intro eq
    have := card_pos.mpr (show (marksB s P Q).Nonempty from ⟨i,mem_B.mpr ⟨hi,eq⟩⟩)
    omega
  omega

theorem Balanced.corner [NeZero N] (h : Balanced A s P Q n)
    (fixed : Fixed A (marksA s P Q n) P Q z) :
    Corner (score s P Q) (marksA s P Q n).card (marksB s P Q).card (HasC s P Q) := by
  have a := h.A_count fixed
  have b := h.top
  have w := h.basic
  have extra := ind_nonneg ((marksA s P Q n).card = 3)
  refine ⟨a,?basic,?spare⟩
  case basic =>
    by_cases c : HasC s P Q
    · by_cases pos : (marksB s P Q).Nonempty
      · obtain ⟨one,zero⟩ := h.C_B c pos
        rw [one,zero]
        norm_num [ind]
        linarith
      · have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
        have few : ((marksA s P Q n).card : ℚ) ≤ 1 := by exact_mod_cast h.C_A c fixed
        rw [zero,Nat.cast_zero]
        linarith
    by_cases pos : (marksB s P Q).Nonempty
    · obtain ⟨wb,few⟩ := h.with_B c pos
      have := card_pos.mpr pos
      rcases show (marksB s P Q).card = 1 ∨ (marksB s P Q).card = 2 by omega with one | two
      · rw [one,Nat.cast_one] at wb ⊢
        have : ((marksA s P Q n).card : ℚ) ≤ 3 := by exact_mod_cast a
        linarith
      · rw [two,Nat.cast_ofNat] at wb ⊢
        have : ((marksA s P Q n).card : ℚ) ≤ 1 := by exact_mod_cast few two
        linarith
    have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
    have wb := h.score_large (h.large c zero)
    rw [zero,Nat.cast_zero]
    by_cases three : (marksA s P Q n).card = 3
    · rw [ind_true three,three,Nat.cast_ofNat]
      rw [three,Nat.cast_ofNat] at wb
      linarith
    · have : ((marksA s P Q n).card : ℚ) ≤ 2 := by exact_mod_cast (show (marksA s P Q n).card ≤ 2 by omega)
      linarith
  case spare =>
    intro zero guard
    rw [zero,Nat.cast_zero,add_zero]
    by_cases c : HasC s P Q
    · have none : ¬ (marksB s P Q).Nonempty := fun pos =>
        guard.resolve_left (not_not.mpr c) (h.C_B c pos).1
      have b0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp none)
      rw [b0,Nat.cast_zero]
      linarith [h.C_only c zero b0]
    by_cases pos : (marksB s P Q).Nonempty
    · have limit : ((marksB s P Q).card : ℚ) ≤ 2 := by exact_mod_cast b
      linarith [(h.with_B c pos).1]
    have b0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
    have wb := h.score_large (h.large c b0)
    rw [zero,Nat.cast_zero] at wb
    rw [b0,Nat.cast_zero]
    linarith

theorem Balanced.center [NeZero N] (h : Balanced A s P Q n) :
    Center (score s P Q) (marksA s P Q n).card (marksB s P Q).card (HasC s P Q) := by
  refine ⟨h.A_cost,?_,?_⟩
  · have w := h.basic
    by_cases pos : (marksB s P Q).Nonempty
    · by_cases c : HasC s P Q
      · have one := (h.C_B c pos).1
        rw [ind_true ⟨c,one⟩,one,Nat.cast_one]
        linarith
      · have limit : ((marksB s P Q).card : ℚ) ≤ 2 := by exact_mod_cast h.top
        rw [ind_false (fun p => c p.1)]
        linarith [(h.with_B c pos).1]
    · have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
      rw [zero,Nat.cast_zero]
      linarith [ind_nonneg (HasC s P Q ∧ (0:ℕ) = 1)]
  · intro c one
    exact (h.C_B c (card_pos.mp (by omega))).2

theorem Cell.edge_marked [NeZero N] (h : Cell A s P Q n)
    (pos : ∀ i ∈ s, 2 ≤ (P i).card) (none : (marksB s P Q).card = 0)
    (fixed : Fixed A t P Q z) (sub : t ⊆ small22 s P Q) :
    score s P Q ≤ ((small22 s P Q).card : ℚ) - t.card := by
  by_cases big : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card
  · exact h.score_marked big fixed sub
  push Not at big
  obtain ⟨i,hi,lt⟩ := big
  have nb : (P i).card + (Q i).card ≠ 3 := fun e => by
    have := card_pos.mpr (show (marksB s P Q).Nonempty from ⟨i,mem_B.mpr ⟨hi,e⟩⟩)
    omega
  have := pos i hi
  have p : (P i).card = 2 := by omega
  have q : (Q i).card = 0 := by omega
  have w : score s P Q = -4 := by
    have eq := h.cross.symm.alone hi (card_eq_zero.mp q)
    rw [score,eq]
    norm_num [total,p,q,mass]
  have count : (t.card : ℚ) ≤ (small22 s P Q).card := by exact_mod_cast card_le_card sub
  linarith

theorem Cell.edge_bound [NeZero N] (h : Cell A s P Q n)
    (no : ¬ HasC s P Q) {a b : ℕ}
    (empty : (marksB s P Q).card = 0 → score s P Q ≤ a ∧ score s P Q ≤ b) :
    score s P Q ≤ (min a b : ℕ) + ((marksB s P Q).card : ℚ) +
      ind ((marksB s P Q).card = 3) - ind ((marksB s P Q).card = 1) := by
  by_cases pos : (marksB s P Q).Nonempty
  · have w := (h.with_B no pos).1
    have := card_pos.mpr pos
    have := h.B_count
    have nn : (0:ℚ) ≤ (min a b : ℕ) := by positivity
    rcases show (marksB s P Q).card = 1 ∨ (marksB s P Q).card = 2 ∨
        (marksB s P Q).card = 3 by omega with e | e | e
    · rw [e,Nat.cast_one] at w ⊢
      rw [ind_false (by decide : (1:ℕ) ≠ 3),ind_true rfl]
      linarith
    · rw [e,Nat.cast_ofNat] at w ⊢
      rw [ind_false (by decide : (2:ℕ) ≠ 3),ind_false (by decide : (2:ℕ) ≠ 1)]
      linarith
    · rw [e,Nat.cast_ofNat] at w ⊢
      rw [ind_true rfl,ind_false (by decide : (3:ℕ) ≠ 1)]
      linarith
  · have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
    have pair := empty zero
    rw [zero]
    simpa [ind] using le_min pair.1 pair.2

end
end Research.Modulus.SignedRows
