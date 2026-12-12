import FormalDomains.Retained

/-! Independent payments on disjoint outputs. When all inputs of
the second center are outputs of the first we can split the newly
created label once more. -/

namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A D X Y U V : Finset (ZMod M)} {c d y : ZMod M}
  {p q r s : ℕ}

theorem allocate {α : Type*} [DecidableEq α] {F G : Finset α}
    (fp : p ≤ F.card) (gq : q ≤ G.card) (tot : p+q ≤ (F ∪ G).card) :
    ∃ X ⊆ F, ∃ Y ⊆ G, X.card = p ∧ Y.card = q ∧ Disjoint X Y := by
  by_cases le : p ≤ (F \ G).card
  · obtain ⟨X,hx,cx⟩ := exists_subset_card_eq le
    obtain ⟨Y,hy,cy⟩ := exists_subset_card_eq gq
    exact ⟨X,hx.trans sdiff_subset,Y,hy,cx,cy,sdiff_disjoint.mono hx hy⟩
  obtain ⟨X,hf,hx,cx⟩ := exists_subsuperset_card_eq sdiff_subset (le_of_not_ge le) fp
  have eq : X ∪ G = F ∪ G := by
    apply Subset.antisymm (union_subset_union hx (Subset.refl _))
    rw [← sdiff_union_self_eq_union (s:=F) (t:=G)]
    exact union_subset_union hf (Subset.refl _)
  have f := card_union_of_disjoint (disjoint_sdiff (s:=X) (t:=G))
  rw [union_sdiff_self_eq_union,eq,cx] at f
  obtain ⟨Y,hy,cy⟩ := exists_subset_card_eq (show q ≤ (G\X).card by omega)
  exact ⟨X,hx,Y,hy.trans sdiff_subset,cx,cy,disjoint_sdiff.mono_right hy⟩

def Pay (A : Finset (ZMod M)) (c d : ZMod M) (D : Finset (ZMod M)) (p q : ℕ) : Prop :=
  ∃ w, Supported A w ∧ w.sum = D.val.sum + p • c + q • d ∧
    w.card = D.card + p + q ∧ (0 < p+q → ¬w.Nodup)

namespace Pay

theorem none (sub : D ⊆ A) (c d : ZMod M) : Pay A c d D 0 0 :=
  ⟨D.val,Supported.of_sub sub,by simp,by simp,by simp⟩

theorem add (a : Pay A c d X p q) (b : Pay A c d Y r s) (disj : Disjoint X Y) :
    Pay A c d (X ∪ Y) (p+r) (q+s) := by
  obtain ⟨u,hu,su,cu,du⟩ := a
  obtain ⟨w,hw,sw,cw,dw⟩ := b
  refine ⟨u+w,hu.add hw,?_,?_,?_⟩
  · rw [Multiset.sum_add,su,sw,val_sum_id,val_sum_id,val_sum_id,sum_union disj,add_smul,add_smul]
    abel
  · rw [Multiset.card_add,cu,cw,card_union_of_disjoint disj]; omega
  · intro h nd
    obtain ⟨nu,nw,_⟩ := Multiset.nodup_add.mp nd
    by_cases left : 0 < p+q
    · exact du left nu
    · exact dw (by omega) nw

theorem more (h : Pay A c d X p q) (sub : X ⊆ D) (safe : D ⊆ A) :
    Pay A c d D p q := by
  have aug := (none (sdiff_subset.trans safe : D \ X ⊆ A) c d).add h sdiff_disjoint
  rwa [zero_add,zero_add,sdiff_union_of_subset sub] at aug

theorem first (d : ZMod M) (sub : X ⊆ outputs A c) : Pay A c d X X.card 0 := by
  obtain ⟨w,hw,cw,sw,dw⟩ := cap_outputs sub X.card le_rfl
  exact ⟨w,hw,by simpa using sw,by simpa using cw,by simpa using dw⟩

theorem second (c : ZMod M) (sub : Y ⊆ outputs A d) : Pay A c d Y 0 Y.card := by
  obtain ⟨w,hw,cw,sw,dw⟩ := cap_outputs sub Y.card le_rfl
  exact ⟨w,hw,by simpa using sw,by simpa using cw,by simpa using dw⟩

theorem single_pair (link : domain A d ⊆ outputs A c) (hy : y ∈ outputs A d) :
    Pay A c d {y} 1 1 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨a,ha,eq⟩ := mem_image.mp (link hx)
  have ax := (mem_domain.mp ha).1
  have bx := (mem_domain.mp hx).1
  have mem : Supported A (a ::ₘ a ::ₘ x ::ₘ 0) := by
    apply Supported.cons ax
    apply Supported.cons ax
    exact Supported.cons bx (by intro u hu; simp at hu)
  refine ⟨_,mem,?_,by simp,by simp⟩
  simp only [Multiset.sum_cons,Multiset.sum_zero,one_smul,singleton_val,Multiset.sum_singleton]
  unfold step at eq ⊢
  linear_combination eq

theorem full_pair (link : domain A d ⊆ outputs A c) (sub : Y ⊆ outputs A d) :
    Pay A c d Y Y.card Y.card := by
  induction Y using Finset.induction_on with
  | empty => exact none (empty_subset _) c d
  | @insert y Y hy ih =>
    have p := single_pair link (sub (mem_insert_self ..))
    have q := ih ((subset_insert _ _).trans sub)
    have a := p.add q (disjoint_singleton_left.mpr hy)
    simpa [card_insert_of_notMem hy,add_comm] using a

theorem part_pair (link : domain A d ⊆ outputs A c) (sub : Y ⊆ outputs A d)
    (le : p ≤ Y.card) : Pay A c d Y p Y.card := by
  obtain ⟨F,hf,cf⟩ := exists_subset_card_eq le
  have a := second c (sdiff_subset.trans sub : Y \ F ⊆ outputs A d)
  have b := full_pair link (hf.trans sub)
  have f := a.add b sdiff_disjoint
  rwa [sdiff_union_of_subset hf,zero_add,card_sdiff_add_card_eq_card hf,cf] at f

theorem disjoint (sub : D ⊆ A)
    (hp : p ≤ (D ∩ outputs A c).card)
    (hq : q ≤ (D ∩ outputs A d).card)
    (tot : p+q ≤ (D ∩ (outputs A c ∪ outputs A d)).card) :
    Pay A c d D p q := by
  rw [inter_union_distrib_left] at tot
  obtain ⟨X,hx,Y,hy,cx,cy,disj⟩ := allocate hp hq tot
  have f := (first d (hx.trans inter_subset_right)).add
    (second c (hy.trans inter_subset_right)) disj
  rw [cx,cy,zero_add,add_zero] at f
  exact f.more (union_subset (hx.trans inter_subset_left) (hy.trans inter_subset_left)) sub

theorem linked (sub : D ⊆ A) (link : domain A d ⊆ outputs A c)
    (hp : p ≤ (D ∩ outputs A c).card)
    (hq : q ≤ (D ∩ outputs A d).card)
    (tot : p+q ≤ (D ∩ (outputs A c ∪ outputs A d)).card) (le : r ≤ q) :
    Pay A c d D (p+r) q := by
  rw [inter_union_distrib_left] at tot
  obtain ⟨X,hx,Y,hy,cx,cy,disj⟩ := allocate hp hq tot
  have f := (first d (hx.trans inter_subset_right)).add
    (part_pair link (hy.trans inter_subset_right) (show r ≤ Y.card by omega)) disj
  rw [cx,cy,zero_add] at f
  exact f.more (union_subset (hx.trans inter_subset_left) (hy.trans inter_subset_left)) sub

end Pay
end
end FormalDomains.Joint
