import FormalRows.Multiple

/-! Splitting a balanced family into its rank-two and higher parts. -/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

def higher (s : Finset ι) (P : ι → Finset (ZMod N)) : Finset ι :=
  s.filter (fun i => (P i).card ≠ 2)

theorem Fixed.higher (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    (big : ∀ i ∈ s, 2 ≤ (P i).card) : High A (SignedRows.higher s P) P Q z where
  toFixed := h.mono (filter_subset _ _)
  board := board
  bal i hi := bal i (mem_filter.mp hi).1
  big i hi := by
    obtain ⟨si,ne⟩ := mem_filter.mp hi
    have := big i si
    omega

theorem Fixed.meets (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) :
    ∀ i ∈ rankRows s P 2, Meets (SignedRows.higher s P) P Q (P i) (Q i) := by
  intro i hi j hj
  obtain ⟨si,eq⟩ := mem_filter.mp hi
  obtain ⟨sj,ne⟩ := mem_filter.mp hj
  have ij : i ≠ j := by rintro rfl; exact ne eq
  have hc := h.crossing_of_balanced board.valid bal
  exact ⟨not_disjoint_iff.mpr (hc i si j sj ij),not_disjoint_iff.mpr (hc.symm i si j sj ij)⟩

theorem total_higher (bal : ∀ i ∈ s, (P i).card = (Q i).card) :
    total s P Q = (rankRows s P 2).card / 16 + total (higher s P) P Q := by
  unfold total rankRows higher
  rw [← sum_filter_add_sum_filter_not s (fun i => (P i).card = 2)]
  congr 1
  have eq : ∀ i ∈ s.filter (fun i => (P i).card = 2), mass (P i).card (Q i).card = 1/16 := by
    intro i hi
    obtain ⟨si,two⟩ := mem_filter.mp hi
    rw [← bal i si,two]
    norm_num [mass]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  ring

theorem Fixed.balanced_multiple [NeZero N] (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card)
    (multiple : 2 ≤ (rankRows s P 2).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 1/4 := by
  have pairs := h.pairs board bal
  have high := h.higher board bal big
  have meet := h.meets board bal
  have count := pairs.count
  change total s P Q ≤ 1/4
  rw [total_higher bal]
  by_cases two : (rankRows s P 2).card = 2
  · have := pairs.two high meet multiple
    rw [two]
    push_cast
    linarith
  have three : (rankRows s P 2).card = 3 := by omega
  have := pairs.three high meet three.ge
  rw [three]
  push_cast
  linarith

end
end Research.Modulus.SignedRows
