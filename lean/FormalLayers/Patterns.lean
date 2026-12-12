import FormalLayers.LabelOrder
import FormalLayers.TailWitnesses

/-! Extract the triangle and the disjoint path patterns from the center
hypotheses. Injectivity of step makes the terminal labels distinct. -/
namespace FormalLayers
open Finset FormalExchange
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M n p : ℕ} {A : Finset (ZMod M)} {c v : ZMod M}

private lemma listFour {α : Type*} {l : List α} (h : l.length = 4) :
    ∃ a b c d, l = [a,b,c,d] := by
  obtain ⟨a,t,rfl,ht⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b,u,rfl,hu⟩ := List.length_eq_succ_iff.mp ht
  obtain ⟨c,d,rfl⟩ := List.length_eq_two.mp hu
  exact ⟨a,b,c,d,rfl⟩

private lemma listSix {α : Type*} {l : List α} (h : l.length = 6) :
    ∃ a b c d e f, l = [a,b,c,d,e,f] := by
  obtain ⟨a,t,rfl,ht⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b,u,rfl,hu⟩ := List.length_eq_succ_iff.mp ht
  obtain ⟨c,d,e,f,rfl⟩ := listFour hu
  exact ⟨a,b,c,d,e,f,rfl⟩

lemma triangle_order (board : Board A) (hn : A.card = 7) (hs : (domain A c).card = 5)
    (ht : (triangles A c).card = 3)
    (hall : ∀ b ∈ domain A c, step c b ∈ domain A c → b ∈ triangles A c) :
    ∃ f, GraphAt A c 7 triangleGraph f := by
  have heq : inner A c = triangles A c := by
    ext x
    exact ⟨fun h => hall x (mem_filter.mp h).1 (mem_filter.mp h).2,fun h =>
      mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩⟩
  have hI : (inner A c).card = 3 := heq.symm ▸ ht
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (triangles A c).card by omega)
  obtain ⟨hb,h₁,h₂,h₃,hne⟩ := mem_filter.mp hb
  have hn₂ : step c (step c b) ≠ step c b :=
    fun e => hne (step_inj board (domain_sub A c h₁) (domain_sub A c hb) e)
  have hn₃ : step c (step c b) ≠ b := by
    intro e
    have e' := congrArg (step c) e
    exact hne (e'.symm.trans h₃)
  let H := [b,step c b,step c (step c b)]
  have he : H.toFinset = inner A c := by
    apply eq_of_subset_of_card_le
    · have h₀ : b ∈ inner A c := mem_filter.mpr ⟨hb,h₁⟩
      have h₁' : step c b ∈ inner A c := mem_filter.mpr ⟨h₁,h₂⟩
      have h₂' : step c (step c b) ∈ inner A c := mem_filter.mpr ⟨h₂,by rwa [h₃]⟩
      simp only [H,List.toFinset_cons,List.toFinset_nil]
      exact insert_subset h₀ (insert_subset h₁' (insert_subset h₂' (empty_subset ..)))
    · have hd : H.Nodup := by simp [H,hne.symm,hn₂.symm,hn₃.symm]
      rw [List.toFinset_card_of_nodup hd,hI]
      exact le_rfl
  have ho : (outer A c).toList.length = 2 := by
    rw [length_toList,outer,card_sdiff_of_subset (inner_sub ..),hs,hI]
  refine graph_of_block board hn he (toList_toFinset _) hI.symm (length_toList _) ?_
  obtain ⟨x,y,hxy⟩ := List.length_eq_two.mp ho
  simp [arranged,triangleGraph,orderBlock,H,hxy,h₃]

def pathGraph (p : ℕ) := if p = 0 then zeroGraph else if p = 1 then oneGraph else twoGraph

lemma paths_arranged (c : ZMod M) {H R : List (ZMod M)} (h : H.length = p)
    (hr : R.length = 6 - 2*p) (hp : p ≤ 2) :
    arranged c (pathGraph p) (orderBlock c H (H.map (step c) ++ R)) := by
  interval_cases p
  · have hE := List.length_eq_zero_iff.mp h
    obtain ⟨a,b,d,e,f,g,rfl⟩ := listSix hr
    simp [arranged,orderBlock,hE,pathGraph,zeroGraph]
  · obtain ⟨a,t,rfl,ht⟩ := List.length_eq_succ_iff.mp h
    rw [List.length_eq_zero_iff.mp ht]
    obtain ⟨b,d,e,f,rfl⟩ := listFour hr
    simp [arranged,orderBlock,pathGraph,oneGraph]
  · obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp h
    obtain ⟨d,e,rfl⟩ := List.length_eq_two.mp hr
    simp [arranged,orderBlock,pathGraph,twoGraph]

lemma paths_order (board : Board A) (hn : A.card = n) (hs : (domain A c).card = 6)
    (hend : ∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c)
    (hI : (inner A c).card = p) (hp : p ≤ 2) :
    ∃ f, GraphAt A c n (pathGraph p) f := by
  let H := (inner A c).toList
  let D := (inner A c).image (step c)
  let R := (outer A c \ D).toList
  have hd : D ⊆ outer A c := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,hz⟩ := mem_filter.mp hy
    exact outer_iff.mpr ⟨hz,hend y hy hz⟩
  have hD : D.card = p := by
    refine (card_image_of_injOn ?_).trans hI
    intro x hx y hy he
    exact step_inj board (domain_sub A c (inner_sub A c hx))
      (domain_sub A c (inner_sub A c hy)) he
  have hR : R.length = 6 - 2*p := by
    rw [show R = (outer A c \ D).toList from rfl,length_toList,card_sdiff_of_subset hd,
      outer,card_sdiff_of_subset (inner_sub ..),hs,hI,hD]
    omega
  have hH : H.length = p := (length_toList _).trans hI
  have hT : (H.map (step c) ++ R).toFinset = outer A c := by
    have e : (H.map (step c)).toFinset = D := by
      ext x
      simp [H,D]
    rw [List.toFinset_append,e,show R = (outer A c \ D).toList from rfl,toList_toFinset,
      union_sdiff_of_subset hd]
  refine graph_of_block board hn (toList_toFinset _) hT (length_toList _) ?_
    (paths_arranged c hH hR hp)
  rw [List.length_append,List.length_map,hH,hR,outer,card_sdiff_of_subset (inner_sub ..),hs,hI]
  omega

variable [NeZero M]

theorem tail_triangle (board : Board A) (hn : A.card = 7) (hs : (domain A c).card = 5)
    (ht : (triangles A c).card = 3)
    (hall : ∀ b ∈ domain A c, step c b ∈ domain A c → b ∈ triangles A c) :
    3 ≤ tailCount A 4 3 0 ∧ 1 ≤ tailCount A 4 0 3 := by
  obtain ⟨_,hg⟩ := triangle_order board hn hs ht hall
  have hc := center_outside board (by omega : 2 ≤ (domain A c).card)
  exact ⟨hg.tail board hc sevenX_ok (by decide),hg.tail board hc sevenY_ok (by decide)⟩

theorem tail_ten (board : Board A) (hn : A.card = 10) (hs : (domain A c).card = 6)
    (hend : ∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c)
    (hI : (inner A c).card = 2) :
    4 ≤ tailCount A 5 4 0 ∧ 10 ≤ tailCount A 5 3 1 ∧ 8 ≤ tailCount A 6 4 0 := by
  obtain ⟨_,hg⟩ := paths_order board hn hs hend hI le_rfl
  have hc := center_outside board (by omega : 2 ≤ (domain A c).card)
  exact ⟨hg.tail board hc tenA_ok (by decide),hg.tail board hc tenB_ok (by decide),
    hg.tail board hc tenC_ok (by decide)⟩

theorem tail_twelve (board : Board A) (hn : A.card = 12) (hs : (domain A c).card = 6)
    (hend : ∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c)
    (hI : (inner A c).card = p) (hp : p ≤ 2) :
    36 ≤ tailCount A 6 4 0 + 10*p := by
  obtain ⟨_,hg⟩ := paths_order board hn hs hend hI hp
  have hc := center_outside board (by omega : 2 ≤ (domain A c).card)
  interval_cases p
  · have h := hg.tail board hc twelveZero_ok (by decide)
    omega
  · have h := hg.tail board hc twelveOne_ok (by decide)
    omega
  · have h := hg.tail board hc twelveTwo_ok (by decide)
    omega

end
#print axioms tail_triangle
#print axioms tail_ten
#print axioms tail_twelve
end FormalLayers
