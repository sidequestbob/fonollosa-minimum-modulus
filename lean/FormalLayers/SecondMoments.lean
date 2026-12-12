import FormalLayers.Indices
import FormalLayers.Ordered

/-! All three L2 identities, before dividing by 2·2^n. -/
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A : Finset G} {a b : G}

def fullRank (b a : G) (m : Finset G × Finset G) :=
  (rowType b a m.1 m.2,m.1.card)

lemma fullAt_eq (A : Finset G) (b a : G) (tr : ℕ × ℕ) :
    fullAt A b a tr.1 tr.2 = (full A b a).filter (fun m => fullRank b a m = tr) := by
  rcases tr with ⟨t,r⟩
  simp only [fullAt,fullRank,Prod.mk.injEq]

lemma fullRank_mem (hv : UniqueSums A) (hd : Doubling A) (hb : b ∈ A)
    (ha : a ∈ A) (hne : a ≠ b) :
    ∀ p ∈ full A b a, fullRank b a p ∈ (ranks A.card).toFinset := by
  intro p hp
  have h := mem_full.mp hp
  exact ranks_iff.mpr ⟨rowType_le ..,h.positive hd hb ha hne,h.size hv hb ha hne⟩

lemma fullRank_sum (hv : UniqueSums A) (hd : Doubling A) (hb : b ∈ A) (ha : a ∈ A)
    (hne : a ≠ b) (f : ℕ × ℕ → ℕ) :
    (∑ p ∈ full A b a, f (fullRank b a p)) =
      ∑ tr ∈ (ranks A.card).toFinset, (fullAt A b a tr.1 tr.2).card * f tr := by
  rw [← sum_fiberwise_of_maps_to' (fullRank_mem hv hd hb ha hne) f]
  exact sum_congr rfl fun tr _ => by rw [fullAt_eq,sum_const,smul_eq_mul]

lemma fullCount_sum (A : Finset G) (f : ℕ × ℕ → ℕ) :
    (∑ b ∈ A, ∑ a ∈ A.erase b, ∑ tr ∈ (ranks A.card).toFinset,
      (fullAt A b a tr.1 tr.2).card * f tr) =
      ∑ tr ∈ (ranks A.card).toFinset, fullCount A tr.1 tr.2 * f tr := by
  simp only [sum_comm (s:=A.erase _) (t:=(ranks A.card).toFinset)]
  rw [sum_comm]
  simp only [fullCount,sum_mul]

variable [Fintype G]

theorem second_moments (hv : UniqueSums A) (hd : Doubling A) (s i : ℕ) :
    2 * (∑ z ∈ repeated A s, localMoment i (plain A s z).card (triple A s z).card) =
      ∑ tr ∈ (ranks A.card).toFinset,
        fullCount A tr.1 tr.2 * restorations A.card s tr.1 tr.2 i := by
  rw [← local_second hv,← fullCount_sum A (fun tr => restorations A.card s tr.1 tr.2 i)]
  refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  rw [coincidence hv hb ha hne,witnesses,card_sigma,
    ← fullRank_sum hv hd hb ha hne (fun tr => restorations A.card s tr.1 tr.2 i)]
  exact sum_congr rfl fun p hp => restored_card (mem_full.mp hp) hv hb ha hne s i

end
#print axioms second_moments
end FormalLayers
