import FormalCenters.Cycles

/-! Selecting a last arrow. At most one input can have a fixed value of four times the label. -/
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {z : ZMod M}

@[simp] lemma step_zero (b : ZMod M) : step 0 b = 2*b := by simp [step,two_mul]

structure Anchor (A : Finset (ZMod M)) (g : ZMod M) : Prop where
  out : (0 : ZMod M) ∉ A
  one : g ∈ A
  two : 2*g ∈ A
  four : 4*g ∉ A
  nz : 4*g ≠ 0

def exterior (A : Finset (ZMod M)) (g : ZMod M) := (A.erase g).erase (2*g)

def LowOutputs (A : Finset (ZMod M)) (g : ZMod M) : Prop :=
  ∃ K : Finset (ZMod M), K ⊆ exterior A g ∧ K ⊆ outputs A 0 ∧ K.card = 6

structure Three (A : Finset (ZMod M)) (g y z : ZMod M) : Prop where
  from_g : g ∈ outputs A 0
  from_y : y ∈ outputs A 0
  from_z : z ∈ outputs A 0
  to_y : 2*y ∈ A
  to_z : 2*z ∈ A
  separate : [g,2*g,y,2*y,z,2*z].Nodup

lemma mem_ext : x ∈ exterior A g ↔ x ≠ 2*g ∧ x ≠ g ∧ x ∈ A := by
  rw [exterior,mem_erase,mem_erase]

lemma ext_sub (A : Finset (ZMod M)) (g : ZMod M) : exterior A g ⊆ A :=
  fun _ h => (mem_ext.mp h).2.2

@[simp] lemma anchor_not_ext (A : Finset (ZMod M)) (g : ZMod M) : g ∉ exterior A g :=
  fun h => (mem_ext.mp h).2.1 rfl

@[simp] lemma double_not_ext (A : Finset (ZMod M)) (g : ZMod M) : 2*g ∉ exterior A g :=
  fun h => (mem_ext.mp h).1 rfl

lemma Anchor.first_nonzero (h : Anchor A g) : g ≠ 0 := fun e => h.out (e ▸ h.one)

lemma Anchor.second_nonzero (h : Anchor A g) : 2*g ≠ 0 := by
  intro e
  have g' := h.two
  exact h.out (e ▸ g')

lemma Anchor.ne (h : Anchor A g) : 2*g ≠ g := by
  intro e
  exact h.first_nonzero (by linear_combination e)

lemma Anchor.ext_size (h : Anchor A g) : (exterior A g).card + 2 = A.card := by
  have p := card_erase_add_one h.one
  have q := card_erase_add_one (mem_erase.mpr ⟨h.ne,h.two⟩)
  unfold exterior
  omega

lemma Anchor.ext_sum (h : Anchor A g) : (exterior A g).val.sum + 3*g = A.val.sum := by
  have p := add_sum_erase A id h.one
  have q := add_sum_erase (A.erase g) id (mem_erase.mpr ⟨h.ne,h.two⟩)
  simp only [id_eq] at p q
  rw [exterior,val_sum_id,val_sum_id]
  linear_combination q + p

lemma Anchor.no_small (h : Anchor A g) {m : ℕ} (hm : 0 < m) (small : m ≤ 4) :
    m • g ≠ 0 := by
  interval_cases m
  · simpa using h.first_nonzero
  · simpa [nsmul_eq_mul] using h.second_nonzero
  · intro e
    rw [nsmul_eq_mul] at e
    norm_num at e
    have eq : 4*g = g := by linear_combination e
    exact h.four (eq.symm ▸ h.one)
  · simpa [nsmul_eq_mul] using h.nz

lemma fourth_injective (board : Board A) {x y : ZMod M}
    (hx : x ∈ domain A 0) (hy : y ∈ domain A 0) (h : 4*x = 4*y) : x = y := by
  have e : step 0 x = step 0 y := by
    refine board.double _ (mem_domain.mp hx).2 _ (mem_domain.mp hy).2 ?_
    rw [step_zero,step_zero]
    linear_combination h
  exact step_inj board (mem_domain.mp hx).1 (mem_domain.mp hy).1 e

lemma good_terminal (board : Board A) (out : (0 : ZMod M) ∉ A)
    (cand : K ⊆ domain A 0) (terminal : ∀ x ∈ K, step 0 x ∉ domain A 0)
    (size : 2 ≤ K.card) : ∃ g ∈ K, Anchor A g := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp size
  have w : ∃ g ∈ K, 4*g ≠ 0 := by
    by_cases h : 4*x = 0
    · exact ⟨y,hy,fun l => ne (fourth_injective board (cand hx) (cand hy) (h.trans l.symm))⟩
    · exact ⟨x,hx,h⟩
  obtain ⟨g,hg,nz⟩ := w
  obtain ⟨gA,g2⟩ := mem_domain.mp (cand hg)
  refine ⟨g,hg,out,gA,by simpa using g2,?_,nz⟩
  intro g4
  apply terminal g hg
  refine mem_domain.mpr ⟨g2,?_⟩
  rwa [step_zero,step_zero,show 2*(2*g) = 4*g by ring]

lemma terminal_ends (h : Short A 0) : ∀ x ∈ ends A 0, step 0 x ∉ domain A 0 := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact h y (mem_starts.mp hy).1 (mem_starts.mp hy).2

lemma ends_domain (A : Finset (ZMod M)) : ends A 0 ⊆ domain A 0 := by
  rw [ends_eq]
  exact inter_subset_left

lemma low_isolated (board : Board A) (size : 7 ≤ (domain A 0).card)
    (hg : g ∈ isolated A 0) : LowOutputs A g := by
  obtain ⟨hd,hno⟩ := mem_sdiff.mp hg
  have gn : g ∉ outputs A 0 := fun h =>
    hno (mem_union_right _ (by rw [ends_eq]; exact mem_inter.mpr ⟨hd,h⟩))
  have sub : (outputs A 0).erase (2*g) ⊆ exterior A g := by
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    exact mem_ext.mpr ⟨ne,fun e => gn (e ▸ hx),outputs_sub A 0 hx⟩
  have k := card_erase_add_one (a:=2*g) (s:=outputs A 0)
    (by exact mem_image.mpr ⟨g,hd,step_zero g⟩)
  rw [outputs_card board] at k
  obtain ⟨K,hK,eq⟩ := exists_subset_card_eq
    (show 6 ≤ ((outputs A 0).erase (2*g)).card by omega)
  exact ⟨K,hK.trans sub,hK.trans (erase_subset ..),eq⟩

lemma three_ends (board : Board A) (h : Short A 0)
    (hg : g ∈ ends A 0) (hy : y ∈ ends A 0) (hz : z ∈ ends A 0)
    (gy : g ≠ y) (gz : g ≠ z) (yz : y ≠ z) :
    Three A g y z := by
  have e := ends_domain A
  have steps (x : ZMod M) (hx : x ∈ ends A 0) : 2*x ∈ A :=
    by simpa using (mem_domain.mp (e hx)).2
  have outs : ends A 0 ⊆ outputs A 0 := by rw [ends_eq]; exact inter_subset_right
  have cross (u v : ZMod M) (hu : u ∈ ends A 0) (hv : v ∈ ends A 0) : u ≠ 2*v := by
    intro he
    exact terminal_ends h v hv (by rw [step_zero,← he]; exact e hu)
  have both (u v : ZMod M) (hu : u ∈ ends A 0) (hv : v ∈ ends A 0) (ne : u ≠ v) :
      2*u ≠ 2*v := by
    intro he
    exact ne (step_inj board (mem_domain.mp (e hu)).1 (mem_domain.mp (e hv)).1
      (by rw [step_zero,step_zero,he] : step 0 u = step 0 v))
  exact ⟨outs hg,outs hy,outs hz,steps y hy,steps z hz,
    by simp [gy,gz,yz,cross _ _ hg hg,cross _ _ hg hy,cross _ _ hg hz,
      cross _ _ hy hy,cross _ _ hy hz,cross _ _ hz hz,
      (cross _ _ hy hg).symm,(cross _ _ hz hg).symm,(cross _ _ hz hy).symm,
      both _ _ hg hy gy,both _ _ hg hz gz,both _ _ hy hz yz]⟩

lemma choose_anchor (board : Board A) (h : Short A 0)
    (size : 6 ≤ (domain A 0).card)
    (many : 7 ≤ (domain A 0).card ∨ 3 ≤ (starts A 0).card) :
    ∃ g, Anchor A g ∧ (LowOutputs A g ∨ ∃ y z, Three A g y z) := by
  have out := center_outside board (show 2 ≤ (domain A 0).card by omega)
  by_cases large : 3 ≤ (starts A 0).card
  · have k : 3 ≤ (ends A 0).card := (ends_card board 0).symm ▸ large
    obtain ⟨g,hg,u⟩ := good_terminal board out (ends_domain A) (terminal_ends h) (by omega)
    have ek := card_erase_add_one hg
    obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (show 1 < ((ends A 0).erase g).card by omega)
    obtain ⟨gy,hy⟩ := mem_erase.mp hy
    obtain ⟨gz,hz⟩ := mem_erase.mp hz
    exact ⟨g,u,.inr ⟨y,z,three_ends board h hg hy hz gy.symm gz.symm ne⟩⟩
  · have count := h.isolated_count board
    have term (x : ZMod M) (hx : x ∈ isolated A 0) : step 0 x ∉ domain A 0 := by
      obtain ⟨hd,no⟩ := mem_sdiff.mp hx
      exact fun t => no (mem_union_left _ (mem_starts.mpr ⟨hd,t⟩))
    obtain ⟨g,hg,u⟩ := good_terminal (K:=isolated A 0) board out sdiff_subset term (by omega)
    exact ⟨g,u,.inl (low_isolated board (by omega) hg)⟩

end
#print axioms choose_anchor
end FormalCenters
