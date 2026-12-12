import FormalLayers.TailEmbedding

/-! Arrange internal sources, terminal sources and their external outputs
in that order. Unused labels of A complete the list of vertices. -/
namespace FormalLayers
open Finset FormalExchange
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M n : ℕ} {A : Finset (ZMod M)} {c v : ZMod M}
variable {E : Graph} {H T L : List (ZMod M)}

def inner (A : Finset (ZMod M)) (c : ZMod M) :=
  (domain A c).filter fun b => step c b ∈ domain A c

def outer (A : Finset (ZMod M)) (c : ZMod M) := domain A c \ inner A c

def orderBlock (c : ZMod M) (H T : List (ZMod M)) :=
  H ++ T ++ T.map (step c)

lemma inner_sub (A : Finset (ZMod M)) (c : ZMod M) : inner A c ⊆ domain A c := filter_subset ..

lemma outer_iff : v ∈ outer A c ↔ v ∈ domain A c ∧ step c v ∉ domain A c := by
  simp only [outer,inner,mem_sdiff,mem_filter]
  tauto

lemma domain_sub (A : Finset (ZMod M)) (c : ZMod M) : domain A c ⊆ A := filter_subset ..

lemma block_eq (hH : H.toFinset = inner A c) (hT : T.toFinset = outer A c) :
    (orderBlock c H T).toFinset = domain A c ∪ (outer A c).image (step c) := by
  have he : (T.map (step c)).toFinset = (outer A c).image (step c) := by
    rw [← hT]
    ext x
    simp
  rw [orderBlock,List.toFinset_append,List.toFinset_append,he,hH,hT,outer,
    union_sdiff_of_subset (inner_sub ..)]

lemma block_data (board : Board A) (hH : H.toFinset = inner A c) (hT : T.toFinset = outer A c)
    (ld : H.length = (inner A c).card) (lt : T.length = (outer A c).card) :
    (orderBlock c H T).toFinset ⊆ A ∧
    (orderBlock c H T).toFinset.card = (orderBlock c H T).length := by
  rw [block_eq hH hT]
  constructor
  · apply union_subset (domain_sub ..)
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact (mem_domain.mp (outer_iff.mp hb).1).2
  · have hd : Disjoint (domain A c) ((outer A c).image (step c)) := by
      refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx'
      exact (outer_iff.mp hb).2 hx
    have hi : Set.InjOn (step c) (outer A c) := by
      intro x hx y hy he
      exact step_inj board (domain_sub A c (outer_iff.mp hx).1)
        (domain_sub A c (outer_iff.mp hy).1) he
    have hc : (outer A c).card + (inner A c).card = (domain A c).card :=
      card_sdiff_add_card_eq_card (inner_sub ..)
    rw [card_union_of_disjoint hd,card_image_of_injOn hi,orderBlock,List.length_append,
      List.length_append,List.length_map,ld,lt]
    omega

def arranged (c : ZMod M) (E : Graph) (L : List (ZMod M)) : Prop :=
  ∀ e ∈ E, e.1 < L.length ∧ e.2 < L.length ∧
    step c (L[e.1]?.getD 0) = L[e.2]?.getD 0

lemma graph_of_list (hA : A.card = n) (hL : L.toFinset ⊆ A)
    (hc : L.toFinset.card = L.length) (hE : arranged c E L) :
    ∃ f, GraphAt A c n E f := by
  let R := (A \ L.toFinset).toList
  let D := L ++ R
  have hD : D.toFinset = A := by
    rw [show D = L ++ (A \ L.toFinset).toList from rfl, List.toFinset_append,
      toList_toFinset,union_sdiff_of_subset hL]
  have hl : D.length = n := by
    rw [show D = L ++ (A \ L.toFinset).toList from rfl,List.length_append,length_toList,
      ← hc,add_comm,card_sdiff_add_card_eq_card hL,hA]
  have hd : D.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(D:Multiset (ZMod M)))).mp
    change D.toFinset.card = D.length
    rw [hD,hl,hA]
  let f := fun i : ℕ => D[i]?.getD 0
  have hf (i : ℕ) (hi : i < D.length) : f i = D[i] := by
    simp [f,List.getElem?_eq_getElem hi]
  have hL' (i : ℕ) (hi : i < L.length) : f i = L[i]?.getD 0 := by
    simp only [f,D,List.getElem?_append_left hi]
  refine ⟨f,?_,?_,?_⟩
  · intro i hi
    have hi' : i < D.length := by rw [hl]; exact mem_range.mp hi
    rw [← hD,hf i hi',List.mem_toFinset]
    exact List.getElem_mem hi'
  · intro i hi j hj he
    have hi' : i < D.length := by rw [hl]; exact mem_range.mp hi
    have hj' : j < D.length := by rw [hl]; exact mem_range.mp hj
    rw [hf i hi',hf j hj'] at he
    have h : (⟨i,hi'⟩ : Fin D.length) = ⟨j,hj'⟩ :=
      List.nodup_iff_injective_getElem.mp hd he
    exact congrArg Fin.val h
  · intro e he
    obtain ⟨h₁,h₂,h₃⟩ := hE e he
    have hh : L.length ≤ n := by rw [← hl,show D = L ++ R from rfl,List.length_append]; omega
    exact ⟨mem_range.mpr (h₁.trans_le hh),by rw [hL' _ h₁,hL' _ h₂,h₃]⟩

lemma graph_of_block (board : Board A) (hA : A.card = n)
    (hH : H.toFinset = inner A c) (hT : T.toFinset = outer A c)
    (ld : H.length = (inner A c).card) (lt : T.length = (outer A c).card)
    (hE : arranged c E (orderBlock c H T)) : ∃ f, GraphAt A c n E f := by
  obtain ⟨hL,hc⟩ := block_data board hH hT ld lt
  exact graph_of_list hA hL hc hE

end
#print axioms graph_of_block
end FormalLayers
