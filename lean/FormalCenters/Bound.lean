import FormalCenters.High

/-! Relating the combined deficit to the circumference of the group. -/
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

structure CenterCosts (A : Finset (ZMod M)) : Prop where
  sharp : Sharp A
  general : ∀ g, Anchor A g → measure (family A g rise) (wt A g) ≤ 135/232
  pinned : ∀ g, Anchor A g → ∀ i ∈ flat A g, i.1.card = 1 →
    measure (family A g rise) (wt A g) ≤ 1/2

variable [NeZero M]

lemma budget_high (h : Anchor A g) (board : Board A) (costs : CenterCosts A)
    (f : Equiv.Perm (Mask (exterior A g))) : Budget A g f highTag (27/32) := by
  refine ⟨fun S => cover (flat A g) (unitWt M) S.val + cover (family A g rise) (wt A g) S.val,
    fun _ => add_nonneg (cover_nonneg _ _ unitWt_pos) (cover_nonneg _ _ (wt_pos A g)),?_,
    fun _ _ _ r _ b t u => cover_high A g r b t u⟩
  rw [sum_add_distrib,sum_cover (family_rows ..),sum_cover (family_rows ..),← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [measure_unit]
  have bal (i : Inventory M) (hi : i ∈ flat A g) := flat_balanced hi
  by_cases one : ∃ i ∈ flat A g, i.1.card = 1
  · obtain ⟨i,hi,e⟩ := one
    have first := (flat_fixed A g).balanced_strict board bal (neg_ne_zero.mpr h.nz)
    linarith [costs.pinned g h i hi e]
  · have big (i : Inventory M) (hi : i ∈ flat A g) : 2 ≤ i.1.card := by
      have := flat_pos h hi
      have : i.1.card ≠ 1 := fun e => one ⟨i,hi,e⟩
      omega
    have first := costs.sharp.bound (flat_fixed A g) bal big 0 (.inl rfl)
    linarith [costs.general g h]

lemma budget_exclusion (h : Anchor A g) (board : Board A) (costs : CenterCosts A)
    (data : LowOutputs A g ∨ ∃ y z, Three A g y z) : 2^A.card ≤ M := by
  obtain ⟨f,d,pos,gaps,size,_⟩ :=
    exterior_gaps board.valid h.one (ext_sub A g) (anchor_not_ext A g)
  obtain ⟨L,lp,ls,low⟩ := budget_low h board.valid data f
  obtain ⟨H,hp,hs,high⟩ := budget_high h board costs f
  have point (S : Mask (exterior A g)) (_ : S ∈ univ) :
      5 ≤ (d S : ℚ) + (L S + H S) := by
    have l := lp S
    have u := hp S
    by_cases small : d S ≤ 4
    · obtain ⟨p,k,b,r⟩ := rule_of_gap h board.valid (mem_powerset.mp S.prop)
        (mem_powerset.mp (f S).prop) (pos S) (gaps S)
      rcases le_or_gt (2*d S) (3+k) with le | lt
      · linarith [low S (d S) k r p b small le]
      · linarith [high S (d S) k r p b small lt]
    · have ge : (5:ℚ) ≤ d S := by exact_mod_cast (show 5 ≤ d S by omega)
      linarith
  have full := sum_le_sum point
  rw [sum_const,card_univ,nsmul_eq_mul,cube_size,sum_add_distrib,sum_add_distrib] at full
  have top : (∑ S, (d S : ℚ)) ≤ (M:ℚ) := by exact_mod_cast size
  have lower : (2:ℚ)^A.card ≤ M := by
    rw [← h.ext_size,pow_add]
    linarith
  exact_mod_cast lower

def FewPaths (A : Finset (ZMod M)) : Prop :=
  ∀ c, (domain A c).card = 6 → (starts A c).card ≤ 2

lemma center_exclusion (board : Board A) (short : M < 2^A.card) (noFour : NoFour A)
    (costs : CenterCosts (shift A c)) (size : 6 ≤ (domain A c).card)
    (many : 7 ≤ (domain A c).card ∨ 3 ≤ (starts A c).card) : False := by
  have sub := shift_board board c
  obtain ⟨g,hg,data⟩ := choose_anchor sub (short_at_six board noFour size).translate
    (by rwa [shift_domain_zero,shift_size])
    (by rwa [shift_domain_zero,shift_starts_zero,shift_size,shift_size])
  have := budget_exclusion hg sub costs data
  rw [shift_size] at this
  omega

theorem centers (board : Board A) (short : M < 2^A.card) (noFour : NoFour A)
    (costs : ∀ c, CenterCosts (shift A c)) : SixBound A ∧ FewPaths A := by
  constructor
  · intro c
    by_contra! h
    exact center_exclusion board short noFour (costs c) (by omega) (.inl h)
  · intro c size
    by_contra! h
    exact center_exclusion board short noFour (costs c) size.ge (.inr h)

end
#print axioms centers
end FormalCenters
