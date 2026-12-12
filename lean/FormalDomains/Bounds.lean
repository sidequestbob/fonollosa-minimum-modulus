import FormalDomains.Binomial

/-! The 23 possible sets of parameters, checked by kernel reduction. -/

namespace FormalDomains.Joint
open Finset
noncomputable section

def Cases (n t : ℕ) : Prop :=
  (t=6 ∧ 10 ≤ n ∧ n ≤ 14) ∨ (t=5 ∧ 10 ≤ n ∧ n ≤ 12) ∨ (t=4 ∧ n=10)

def count (link : Bool) (n u v s a b : ℕ) :=
  let w := u+v-s
  cells (u-s) (v-s) s (n-w) fun l i j k =>
    if qualify link n u v w a b l i j k then 1 else 0

theorem kept_count {M : ℕ} {A U V : Finset (ZMod M)}
    (hu : U ⊆ A) (hv : V ⊆ A) (link : Bool) (a b : ℕ) :
    (kept A U V link a b).card = count link A.card U.card V.card (U ∩ V).card a b := by
  have eq := card_union_add_card_inter U V
  have cu := card_sdiff_add_card_inter U V
  have cv := card_sdiff_add_card_inter V U
  rw [inter_comm V U] at cv
  have f := sum_cells hu hv (fun l i j k =>
    if qualify link A.card U.card V.card (U ∪ V).card a b l i j k then 1 else 0)
  rw [kept,card_filter,count]
  rw [show U.card + V.card - (U ∩ V).card = (U ∪ V).card by omega,
    show U.card - (U ∩ V).card = (U\V).card by omega,
    show V.card - (U ∩ V).card = (V\U).card by omega,
    ← card_sdiff_of_subset (union_subset hu hv)]
  exact f

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem lower (n t s : ℕ) (cases : Cases n t) (ov : s ≤ 2) (space : 6+t ≤ n+s) :
    7*2^n < 3*(count (t == 4) n 6 t s 0 0 + 2*count (t == 4) n 6 t s 1 0) := by
  rcases cases with ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩ | ⟨rfl,rfl⟩
  · interval_cases n <;> interval_cases s <;> first | omega | decide +kernel
  · interval_cases n <;> interval_cases s <;> first | omega | decide +kernel
  · interval_cases s <;> decide +kernel

theorem kept_lower {M : ℕ} {A U V : Finset (ZMod M)}
    (hu : U ⊆ A) (hv : V ⊆ A) (six : U.card = 6) (cases : Cases A.card V.card)
    (ov : (U ∩ V).card ≤ 2) :
    7*2^A.card < 3*((kept A U V (V.card == 4) 0 0).card +
      2*(kept A U V (V.card == 4) 1 0).card) := by
  have h := card_le_card (union_subset hu hv)
  have f := card_union_add_card_inter U V
  rw [kept_count hu hv,kept_count hu hv,six]
  exact lower _ _ _ cases ov (by omega)

end
#print axioms lower
end FormalDomains.Joint
