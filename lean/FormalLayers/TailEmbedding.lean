import FormalLayers.TailTests
import FormalLayers.TailCenters
import FormalLayers.Buckets

/-! Any center containing one of the tested graphs gives at least the
certified number of distinct repeated sums with the required pivots. -/
namespace FormalLayers
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M n s a b k : ℕ} {A W : Finset (ZMod M)} {c u v : ZMod M}
variable {E : Graph} {I : Finset ℕ} {B : Finset (Finset ℕ)}

structure GraphAt (A : Finset (ZMod M)) (c : ZMod M) (n : ℕ) (E : Graph)
    (f : ℕ → ZMod M) : Prop where
  inside : ∀ i ∈ range n, f i ∈ A
  inj : Set.InjOn f (range n)
  arrows : ∀ e ∈ E, e.1 ∈ range n ∧ step c (f e.1) = f e.2

lemma center_mask (hu : u ∈ W) (he : step c v = u) (hs : W.card + 1 = s) :
    dblStamp v (W.erase u) = (c + W.val.sum,s) := by
  have hh : u ::ₘ (W.erase u).val = W.val := by rw [erase_val,Multiset.cons_erase hu]
  have hc : 0 < W.card := card_pos.mpr ⟨u,hu⟩
  apply Prod.ext
  · change (W.erase u).val.sum + (v+v) = c + W.val.sum
    conv => rhs; rw [← hh,Multiset.sum_cons]
    unfold step at he
    linear_combination he
  · change (W.erase u).card + 2 = s
    rw [card_erase_of_mem hu]
    omega

lemma no_loop (hc : c ∉ A) (hv : v ∈ A) : v ≠ step c v := by
  intro he
  have eq : c = v := by unfold step at he; linear_combination he
  exact hc (eq.symm ▸ hv)

variable {f : ℕ → ZMod M}

lemma GraphAt.sub (h : GraphAt A c n E f) (hi : I ⊆ range n) : I.image f ⊆ A := by
  intro x hx
  obtain ⟨i,hj,rfl⟩ := mem_image.mp hx
  exact h.inside _ (hi hj)

lemma GraphAt.size (h : GraphAt A c n E f) (hi : I ⊆ range n) :
    (I.image f).card = I.card :=
  card_image_of_injOn (h.inj.mono (show (I:Set ℕ) ⊆ range n from hi))

lemma GraphAt.source (h : GraphAt A c n E f) {i : ℕ} (hi : i ∈ inputs E I) :
    i ∈ range n ∧ f i ∈ A ∧ step c (f i) ∈ I.image f := by
  obtain ⟨⟨j,l⟩,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨he,hj⟩ := mem_filter.mp hp
  obtain ⟨hj',e⟩ := h.arrows (j,l) he
  exact ⟨hj',h.inside _ hj',e.symm ▸ mem_image_of_mem f hj⟩

lemma GraphAt.plain (h : GraphAt A c n E f) (hi : I ⊆ range n)
    (hs : I.card + 1 = s) :
    (inputs E I \ I).card ≤ (plain A s (c+(I.image f).val.sum)).card := by
  refine card_le_card_of_injOn f ?_ (h.inj.mono ?_)
  · intro i hx
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hx
    obtain ⟨hr,ha,hu⟩ := h.source hin
    refine plain_iff.mpr ⟨ha,_,(erase_subset ..).trans (h.sub hi),?_,
      center_mask hu rfl (by rw [h.size hi,hs])⟩
    intro hy
    obtain ⟨j,hj,e⟩ := mem_image.mp (mem_erase.mp hy).2
    exact hout ((h.inj (hi hj) hr e) ▸ hj)
  · exact fun _ hx => (h.source (mem_sdiff.mp hx).1).1

lemma GraphAt.triple (h : GraphAt A c n E f) (hc : c ∉ A) (hi : I ⊆ range n)
    (hs : I.card + 1 = s) :
    (inputs E I ∩ I).card ≤ (triple A s (c+(I.image f).val.sum)).card := by
  refine card_le_card_of_injOn f ?_ (h.inj.mono ?_)
  · intro i hx
    obtain ⟨hin,hI⟩ := mem_inter.mp hx
    obtain ⟨_,ha,hu⟩ := h.source hin
    exact triple_iff.mpr ⟨ha,_,(erase_subset ..).trans (h.sub hi),
      mem_erase.mpr ⟨no_loop hc ha,mem_image_of_mem f hI⟩,
      center_mask hu rfl (by rw [h.size hi,hs])⟩
  · exact fun _ hx => hi (mem_inter.mp hx).2

variable [NeZero M]

theorem GraphAt.tail (h : GraphAt A c n E f) (board : Board A) (hc : c ∉ A)
    (hw : witnessesTail E n s a b k B) (hpos : 0 < a+b) :
    k ≤ tailCount A s a b := by
  have hv : UniqueSums A := unique_of_valid board.valid
  obtain ⟨hcard,hmem⟩ := hw
  refine hcard.trans (card_le_card_of_injOn (fun I : Finset ℕ => c + (I.image f).val.sum) ?_ ?_)
  · intro I hI
    obtain ⟨hi,hs,ha,hb⟩ := hmem I hI
    have hx := ha.trans (h.plain hi hs)
    have hy := hb.trans (h.triple hc hi hs)
    refine mem_filter.mpr ⟨?_,hx,hy⟩
    have hn : (labels A s (c+(I.image f).val.sum)).Nonempty :=
      card_pos.mp (by rw [labels_card hv]; omega)
    obtain ⟨v,hv'⟩ := hn
    obtain ⟨hv',U,hu,e⟩ := labels_iff.mp hv'
    exact repeated_of_mask hv hv' hu e
  · intro I hI J hJ he
    obtain ⟨hi,hs,_,_⟩ := hmem I hI
    obtain ⟨hj,ht,_,_⟩ := hmem J hJ
    have heq : I.image f = J.image f :=
      same_subset hv (h.sub hi) (h.sub hj) (Prod.ext (add_left_cancel he)
        (show (I.image f).card = (J.image f).card by rw [h.size hi,h.size hj]; omega))
    exact image_injOn_powerset_of_injOn h.inj (mem_powerset.mpr hi) (mem_powerset.mpr hj) heq

end
#print axioms GraphAt.tail
end FormalLayers
