import FormalRows.Decompose

/-!
A conditioned cell on four core positions. The index n records the
original rank. The functions P,Q in this file are the residual signs.
The score is twice the weight used in the nine-assignment argument.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*}

def marksA (s : Finset ι) (P Q : ι → Finset α) (n : ι → ℕ) :=
  (small22 s P Q).filter (fun i => n i = 3)

def marksB (s : Finset ι) (P Q : ι → Finset α) :=
  s.filter (fun i => (P i).card + (Q i).card = 3)

def HasC (s : Finset ι) (P Q : ι → Finset α) : Prop :=
  ∃ i ∈ s, (P i).card = 1 ∧ (Q i).card = 1

def score (s : Finset ι) (P Q : ι → Finset α) : ℚ := 64 * total s P Q - 20

section
variable {s : Finset ι} {P Q : ι → Finset α} {n : ι → ℕ} {i : ι}

theorem mem_A : i ∈ marksA s P Q n ↔
    i ∈ s ∧ (P i).card = 2 ∧ (Q i).card = 2 ∧ n i = 3 := by
  simp only [marksA,small22,mem_filter,and_assoc]

theorem mem_B : i ∈ marksB s P Q ↔ i ∈ s ∧ (P i).card + (Q i).card = 3 :=
  mem_filter

theorem marksA_symm (s : Finset ι) (P Q : ι → Finset α) (n : ι → ℕ) :
    marksA s Q P n = marksA s P Q n := by ext; simp only [mem_A]; tauto

theorem marksB_symm (s : Finset ι) (P Q : ι → Finset α) :
    marksB s Q P = marksB s P Q := by ext; simp only [mem_B,add_comm]

theorem hasC_symm (s : Finset ι) (P Q : ι → Finset α) :
    HasC s Q P ↔ HasC s P Q := by simp only [HasC,and_comm]

theorem score_symm (s : Finset ι) (P Q : ι → Finset α) :
    score s Q P = score s P Q := by rw [score,total_symm,score]

end

variable {N : ℕ} {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z : ZMod N}

structure Cell (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (n : ι → ℕ) : Prop extends Rows A s P Q where
  board : Board A
  cross : Crossing s P Q
  rank : ∀ i ∈ s, 3 ≤ n i
  lp : ∀ i ∈ s, (P i).card + 1 ≤ n i
  lq : ∀ i ∈ s, (Q i).card + 1 ≤ n i
  lower : ∀ i ∈ s, 2*n i ≤ (P i).card + (Q i).card + 4
  full : ∃ z, ∀ i ∈ s, 2*n i = (P i).card + (Q i).card + 4 → disp (P i) (Q i) = z

theorem Cell.symm (h : Cell A s P Q n) : Cell A s Q P n where
  pos := h.neg
  neg := h.pos
  disj i hi := (h.disj i hi).symm
  inj i hi j hj p q := h.inj i hi j hj q p
  board := h.board
  cross := h.cross.symm
  rank := h.rank
  lp := h.lq
  lq := h.lp
  lower i hi := by rw [add_comm (Q i).card]; exact h.lower i hi
  full := by
    obtain ⟨z,f⟩ := h.full
    refine ⟨-z,?_⟩
    intro i hi eq
    rw [add_comm (Q i).card] at eq
    rw [← f _ hi eq]
    exact (neg_sub _ _).symm

theorem Cell.B_size (h : Cell A s P Q n) (hi : i ∈ marksB s P Q) :
    n i = 3 ∧ (((P i).card = 2 ∧ (Q i).card = 1) ∨ ((P i).card = 1 ∧ (Q i).card = 2)) := by
  obtain ⟨si,e⟩ := mem_B.mp hi
  have := h.rank i si
  have := h.lower i si
  have := h.lp i si
  have := h.lq i si
  omega

theorem Cell.support (h : Cell A s P Q n) (hi : i ∈ s) :
    2 ≤ (P i).card + (Q i).card := by
  have := h.rank i hi
  have := h.lower i hi
  omega

theorem Cell.unique_C (h : Cell A s P Q n) (hi : i ∈ s) (hj : j ∈ s)
    (pi : (P i).card = 1) (qi : (Q i).card = 1)
    (pj : (P j).card = 1) (qj : (Q j).card = 1) : i = j := by
  obtain ⟨z,f⟩ := h.full
  have := h.rank i hi
  have := h.lower i hi
  have := h.rank j hj
  have := h.lower j hj
  exact h.toRows.unique_small h.board hi hj pi qi pj qj
    ((f _ hi (by omega)).trans (f _ hj (by omega)).symm)

theorem Cell.basic [NeZero N] (h : Cell A s P Q n) : SignedRows.score s P Q ≤ 4 := by
  have bound := h.cross.support_two h.disj (fun _ hi => h.support hi)
    (no_opposite_of_unique (fun _ hi _ hj => h.unique_C hi hj))
  unfold SignedRows.score
  linarith

theorem Cell.A_count (h : Cell A s P Q n) (fixed : Fixed A (marksA s P Q n) P Q z) :
    (marksA s P Q n).card ≤ 3 :=
  (show Pairs A (marksA s P Q n) P Q z from
    ⟨fixed,h.board,fun _ hi => (mem_A.mp hi).2.1,fun _ hi => (mem_A.mp hi).2.2.1⟩).count

theorem Cell.A_cost [NeZero N] (h : Cell A s P Q n) : (marksA s P Q n).card ≤ 6 := by
  have sub : marksA s P Q n ⊆ s := fun _ hi => (mem_A.mp hi).1
  have bound := bollobas (fun i hi => h.disj i (sub hi)) (h.cross.mono sub)
  have eq (i : ι) (hi : i ∈ marksA s P Q n) : cost (P i).card (Q i).card = 1/6 := by
    obtain ⟨_,p,q,_⟩ := mem_A.mp hi
    norm_num [p,q,cost,Nat.choose]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul] at bound
  have : ((marksA s P Q n).card : ℚ) ≤ 6 := by linarith
  exact_mod_cast this

theorem Cell.score_marked [NeZero N] (h : Cell A s P Q n)
    (big : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card)
    (fixed : Fixed A t P Q z) (sub : t ⊆ small22 s P Q) :
    SignedRows.score s P Q ≤ ((small22 s P Q).card : ℚ) - t.card := by
  have bound := mass_s4 h.toRows h.board h.cross big fixed sub
  unfold SignedRows.score total
  linarith

theorem Cell.score_large [NeZero N] (h : Cell A s P Q n)
    (big : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card) :
    SignedRows.score s P Q ≤ (marksA s P Q n).card := by
  obtain ⟨z,f⟩ := h.full
  let t := (small22 s P Q).filter (fun i => n i ≠ 3)
  have sub : t ⊆ small22 s P Q := filter_subset _ _
  have sub' : t ⊆ s := sub.trans (filter_subset _ _)
  have fixed : Fixed A t P Q z := by
    refine ⟨h.toRows.mono sub',?_⟩
    intro i hi
    obtain ⟨mem,ne⟩ := mem_filter.mp hi
    obtain ⟨si,p,q⟩ := mem_filter.mp mem
    have := h.rank i si
    have := h.lower i si
    exact f _ si (by omega)
  have card : (marksA s P Q n).card + t.card = (small22 s P Q).card :=
    card_filter_add_card_filter_not (fun i => n i = 3)
  have cast : ((marksA s P Q n).card : ℚ) + t.card = (small22 s P Q).card := by exact_mod_cast card
  linarith [h.score_marked big fixed sub]

end
end Research.Modulus.SignedRows
