import FormalRows.Nine
import FormalRows.IncidenceB
import FormalRows.Edges

/-! Completing the one-rank-two case by summing the nine sites. -/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A C : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {z a b c d : ZMod N}

theorem Face.scores (h : Face A s P Q z n C a b c d) :
    siteW s P Q C {c,d} + siteW s P Q C {a,c} + siteW s P Q C {b,c} +
      siteW s P Q C {b,d} + siteW s P Q C {a,d} + siteW s P Q C {c} +
      siteW s P Q C {b,c,d} + siteW s P Q C {d} + siteW s P Q C {a,c,d} ≤ 24 := by
  have center := h.center
  rw [h.sum_A] at center
  have third := h.swapQ.edge.symm
  rw [pair_comm d c] at third
  exact nine_scores h.corner h.swapP.corner h.swapP.swapQ.corner h.swapQ.corner center
    h.edge h.upper_edge third h.swapP.upper_edge.symm h.sum_B

theorem Face.bound (h : Face A s P Q z n C a b c d) : total s P Q ≤ 51/256 := by
  have cov := cover_one h.letters h.meets
  rw [← h.core] at cov
  have bound : 2^C.card * total s P Q ≤
      localMass s P Q C {c} + localMass s P Q C {d} + localMass s P Q C {a,c} +
      localMass s P Q C {a,d} + localMass s P Q C {b,c} + localMass s P Q C {b,d} +
      localMass s P Q C {c,d} + localMass s P Q C {a,c,d} + localMass s P Q C {b,c,d} := by
    apply le_trans (cov.sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q C)
    exact le_of_eq (sum_singleton _ _)
  have w := h.scores
  rw [h.size] at bound
  unfold siteW score at w
  unfold localMass at bound
  linarith only [w,bound]

theorem Fixed.balanced_single (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card)
    (single : (rankRows s P 2).card = 1) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 67/256 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (rankRows s P 2).card by omega)
  have pairs := h.pairs board bal
  have p := pairs.left i hi
  have q := pairs.right i hi
  obtain ⟨a,b,_,pi⟩ := card_eq_two.mp p
  obtain ⟨c,d,_,qi⟩ := card_eq_two.mp q
  have letters := pair_disj p q (pairs.disj i hi) pi qi
  have meet := h.meets board bal i hi
  rw [pi,qi] at meet
  have face : Face A (SignedRows.higher s P) P Q z (fun k => (P k).card) {a,b,c,d} a b c d :=
    ⟨h.higher board bal big,letters,rfl,meet,fun _ _ => rfl⟩
  change total s P Q ≤ 67/256
  rw [total_higher bal,single,Nat.cast_one]
  linarith only [face.bound]

end
end Research.Modulus.SignedRows
