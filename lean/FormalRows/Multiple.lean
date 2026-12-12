import FormalRows.PairBounds
import FormalRows.TripleBounds

/-!
Two or three rank-two rows. Classify them up to relabelling and exchange
of signs, then apply the corresponding verified assignment bounds.
-/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j k : ι}

theorem Pairs.two (h : Pairs A s P Q z) (high : High A t P Q z)
    (meet : ∀ i ∈ s, Meets t P Q (P i) (Q i)) (size : 2 ≤ s.card) : total t P Q ≤ 1/8 := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp size
  have mi := meet i hi
  have mj := meet j hj
  by_cases q : Disjoint (Q i) (Q j)
  case neg =>
    obtain ⟨a,b,c,d,e,l,pi,qi,pj,qj⟩ := h.shared hi hj ne q
    rw [pi,qi] at mi
    rw [pj,qj] at mj
    exact high.cap_cead l mi mj
  by_cases p : Disjoint (P i) (P j)
  case neg =>
    obtain ⟨a,b,c,d,e,l,qi,pi,qj,pj⟩ := h.symm.shared hi hj ne p
    rw [pi,qi] at mi
    rw [pj,qj] at mj
    rw [← total_symm]
    exact high.symm.cap_cead l mi.symm mj.symm
  obtain ⟨a,b,c,d,e,f,one,two,pi,qi,pj,qj⟩ := h.label hi hj ne
  rw [pi,qi] at mi
  rw [pj,qj] at mj
  simp only [pi,qi,pj,qj,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton] at p q
  by_cases ed : e = d
  · subst e
    by_cases fb : f = b
    · subst f
      exact high.cap_cdab one mi mj
    have letters : Five a b c d f := by unfold Five Four at *; grind only
    exact high.cap_cdae letters mi mj
  by_cases fb : f = b
  · subst f
    have letters : Five c d a b e := by unfold Five Four at *; grind only
    rw [← total_symm]
    exact high.symm.cap_cdae letters mi.symm mj.symm
  have letters : Six a b c d e f := by unfold Six Five Four at *; grind only
  exact high.cap_ceaf letters mi mj

theorem Pairs.three_shared (h : Pairs A s P Q z) (high : High A t P Q z)
    (meet : ∀ i ∈ s, Meets t P Q (P i) (Q i)) (size : 3 ≤ s.card)
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (share : ¬ Disjoint (Q i) (Q j)) :
    total t P Q ≤ 1/16 := by
  classical
  have third : ∃ k ∈ s, i ≠ k ∧ j ≠ k := by
    by_contra! no
    have sub : s ⊆ {i,j} := by
      intro k hk
      by_cases eq : i = k
      · simp [eq]
      · simp [no k hk eq]
    have := card_le_card sub
    rw [card_pair ne] at this
    omega
  obtain ⟨k,hk,ik,jk⟩ := third
  obtain ⟨a,b,c,d,e,l,pi,qi,pj,qj⟩ := h.shared hi hj ne share
  have mi := meet i hi
  have mj := meet j hj
  have mk := meet k hk
  rw [pi,qi] at mi
  rw [pj,qj] at mj
  have choices := third_shared l (h.left k hk) (h.right k hk) (h.disj k hk)
    (by rw [← pi,← qi]; exact h.clash hi hk ik)
    (by rw [← pj,← qj]; exact h.clash hj hk jk)
  rcases choices with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨dk,dis,other⟩
  · rw [p,q] at mk; exact high.cap_cead_acbe l mi mj mk
  · rw [p,q] at mk; exact high.cap_cead_adbe l mi mj mk
  · rw [p,q] at mk; exact high.cap_cead_bdae l mi mj mk
  · rw [p,q] at mk; exact high.cap_cead_cdbe l mi mj mk
  · rw [p,q] at mk; exact high.cap_cead_debc l mi mj mk
  obtain ⟨f,df,p⟩ := pair_of_member (h.left k hk) dk
  rw [p] at mk dis
  have six : Six a b c d e f := by
    simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton] at dis
    unfold Six
    grind only
  rcases other with q | q | q | q
  · rw [q] at mk; exact high.cap_cead_dfac six mi mj mk
  · rw [q] at mk; exact high.cap_cead_dfae six mi mj mk
  · rw [q] at mk; exact high.cap_cead_dfbc six mi mj mk
  · rw [q] at mk; exact high.cap_cead_dfbe six mi mj mk

theorem Pairs.three (h : Pairs A s P Q z) (high : High A t P Q z)
    (meet : ∀ i ∈ s, Meets t P Q (P i) (Q i)) (size : 3 ≤ s.card) : total t P Q ≤ 1/16 := by
  by_cases qs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Q i) (Q j)
  case neg =>
    push Not at qs
    obtain ⟨i,hi,j,hj,ne,q⟩ := qs
    exact h.three_shared high meet size hi hj ne q
  by_cases ps : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i) (P j)
  case neg =>
    push Not at ps
    obtain ⟨i,hi,j,hj,ne,p⟩ := ps
    rw [← total_symm]
    exact h.symm.three_shared high.symm (fun r hr => (meet r hr).symm) size hi hj ne p
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp size
  obtain ⟨a,b,c,d,e,f,one,two,pi,qi,pj,qj⟩ := h.label hi hj ij
  have pik := ps i hi k hk ik
  have pjk := ps j hj k hk jk
  have qik := qs i hi k hk ik
  have qjk := qs j hj k hk jk
  have pij := ps i hi j hj ij
  have qij := qs i hi j hj ij
  have ci := h.clash hi hk ik
  have cj := h.clash hj hk jk
  obtain ⟨x,y,xy,pk⟩ := card_eq_two.mp (h.left k hk)
  obtain ⟨u,v,uv,qk⟩ := card_eq_two.mp (h.right k hk)
  simp only [pi,qi,pj,qj,pk,qk,Clash,disjoint_insert_left,disjoint_singleton_left,
    mem_insert,mem_singleton,Four] at pik pjk qik qjk pij qij ci cj one two
  have whole : Six a b c d e f ∧ ({x,y} : Finset _) = {d,f} ∧ ({u,v} : Finset _) = {b,e} := by
    simp only [Six,Five,Four,pair_eq_or]
    grind (splits := 20) only
  have mi := meet i hi
  have mj := meet j hj
  have mk := meet k hk
  rw [pi,qi] at mi
  rw [pj,qj] at mj
  rw [pk,qk,whole.2.1,whole.2.2] at mk
  exact high.cap_ceaf_dfbe whole.1 mi mj mk

end
end Research.Modulus.SignedRows
