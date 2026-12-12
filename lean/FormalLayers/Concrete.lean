import FormalLayers.Patterns
import FormalLayers.NormalizeUses

/-! Concrete profiles from the §6 classification and exceptional-center
hypotheses. All length variables are fixed by the actual set. -/
namespace FormalLayers
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {x : Var → ℝ}

lemma raw_seven (board : Board A) (ht : TailCenters A x) (hn : A.card = 7) :
    21*x .tri ≤ (tailCount A 4 3 0:ℝ) ∧ 7*x .tri ≤ (tailCount A 4 0 3:ℝ) := by
  by_cases h : 0 < x .tri
  · obtain ⟨hl,c,hs,htri,hall⟩ := ht.triangle hn h
    obtain ⟨hx,hy⟩ := tail_triangle board hn hs htri hall
    exact ⟨hl.trans (by exact_mod_cast hx),le_trans (show 7*x .tri ≤ 1 by linarith)
      (by exact_mod_cast hy)⟩
  · have hh := le_of_not_gt h
    exact ⟨le_trans (by linarith : 21*x .tri ≤ 0) (by positivity),
      le_trans (by linarith : 7*x .tri ≤ 0) (by positivity)⟩

lemma raw_ten (board : Board A) (he : ExchangeProfile A.card x) (ht : TailCenters A x)
    (hn : A.card = 10) :
    4*H6 A.card x ≤ (tailCount A 5 4 0:ℝ) ∧
    10*H6 A.card x ≤ (tailCount A 5 3 1:ℝ) ∧ 8*H6 A.card x ≤ (tailCount A 6 4 0:ℝ) := by
  by_cases h : 0 < H6 A.card x
  · obtain ⟨c,hs,hend,hi,hH⟩ := ht.six (.inl hn) h
    change ((inner A c).card:ℝ) = _ at hi
    have h₁ := he.pathMin (by omega) (by omega)
    have h₂ := he.pathMax (by omega) (by omega)
    have hh : (A.card:ℝ) = 10 := by exact_mod_cast hn
    rw [hh] at h₁
    have hp : (inner A c).card = 2 := by
      exact_mod_cast (show ((inner A c).card:ℝ) = 2 by linarith)
    obtain ⟨ha,hb,hc⟩ := tail_ten board hn hs hend hp
    rw [hH,mul_one,mul_one,mul_one]
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hb,by exact_mod_cast hc⟩
  · have hh := le_of_not_gt h
    exact ⟨le_trans (by linarith : 4*H6 A.card x ≤ 0) (by positivity),
      le_trans (by linarith : 10*H6 A.card x ≤ 0) (by positivity),
      le_trans (by linarith : 8*H6 A.card x ≤ 0) (by positivity)⟩

lemma raw_twelve (board : Board A) (he : ExchangeProfile A.card x) (ht : TailCenters A x)
    (hn : A.card = 12) :
    36*H6 A.card x - 10*(pairs A.card:ℝ)*singleMatch x 4 ≤ (tailCount A 6 4 0:ℝ) := by
  by_cases h : 0 < H6 A.card x
  · obtain ⟨c,hs,hend,hi,hH⟩ := ht.six (.inr hn) h
    change ((inner A c).card:ℝ) = _ at hi
    have h₂ := he.pathMax (by omega) (by omega)
    have hp : (inner A c).card ≤ 2 := by
      exact_mod_cast (show ((inner A c).card:ℝ) ≤ 2 by linarith)
    have hh := tail_twelve board hn hs hend rfl hp
    rw [hH,mul_one,mul_assoc (10:ℝ),← hi,sub_le_iff_le_add]
    exact_mod_cast hh
  · have hB : 0 ≤ singleMatch x 4 := (he.fracBounds 1 4).1
    have h' : (0:ℝ) ≤ 10*pairs A.card * singleMatch x 4 := by positivity
    have hh : (0:ℝ) ≤ tailCount A 6 4 0 := by positivity
    linarith

theorem concrete_tails (board : Board A) (he : ExchangeProfile A.card x) (ht : TailCenters A x) :
    TailProfile A.card (withLayers A x) where
  tail7x hn := by
    rw [tailFreq_val x (unique_of_valid board.valid) board.double (by decide) (by omega)
      (by decide),div_le_div_iff_of_pos_right (N_pos _)]
    exact (raw_seven board ht hn).1
  tail7y hn := by
    rw [tailFreq_val x (unique_of_valid board.valid) board.double (by decide) (by omega)
      (by decide),div_le_div_iff_of_pos_right (N_pos _)]
    exact (raw_seven board ht hn).2
  tail10a hn := by
    rw [tailFreq_val x (unique_of_valid board.valid) board.double (by decide) (by omega)
      (by decide),div_le_div_iff_of_pos_right (N_pos _)]
    exact (raw_ten board he ht hn).1
  tail10b hn := by
    rw [tailFreq_val x (unique_of_valid board.valid) board.double (by decide) (by omega)
      (by decide),div_le_div_iff_of_pos_right (N_pos _)]
    exact (raw_ten board he ht hn).2.1
  tail10c hn := by
    rw [tailFreq_val x (unique_of_valid board.valid) board.double (by decide) (by omega)
      (by decide),div_le_div_iff_of_pos_right (N_pos _)]
    exact (raw_ten board he ht hn).2.2
  tail12 hn := by
    rw [tailFreq_val x (unique_of_valid board.valid) board.double (by decide) (by omega)
      (by decide),div_le_div_iff_of_pos_right (N_pos _)]
    exact raw_twelve (x:=x) board he ht hn

theorem exchange_transport (he : ExchangeProfile A.card x)
    (hx : ∀ t r, x (.exchange t r) = exchangeMass A t r) :
    ExchangeProfile A.card (withLayers A x) where
  fracBounds := he.fracBounds
  massBounds := he.massBounds
  exchangeBounds t r := by
    change inUnit (exchangeMass A t r)
    rw [← hx]
    exact he.exchangeBounds t r
  triBounds := he.triBounds
  rank t r h := by
    change exchangeMass A t r = rankValue A.card x t r
    rw [← hx,he.rank t r h]
  total := he.total
  helpers := he.helpers
  orderThree := he.orderThree
  separation := he.separation
  matchTwo := he.matchTwo
  matchThree := he.matchThree
  matchMass := he.matchMass
  missingTwo := he.missingTwo
  missingMass := he.missingMass
  properLimit := he.properLimit
  properSep := he.properSep
  endpoints := he.endpoints
  joint := he.joint
  siblings := he.siblings
  triangle := he.triangle
  isolated := he.isolated
  last := he.last
  domain := he.domain
  five := he.five
  six := he.six
  together := he.together
  small := he.small
  noneSix := he.noneSix
  oneSix := he.oneSix
  excludeFive := he.excludeFive
  pathMin := he.pathMin
  pathMax := he.pathMax
  four := he.four
  three := he.three

theorem concrete_profiles (board : Board A) (hn : 6 ≤ A.card) (hm : M < 2^A.card)
    (he : ExchangeProfile A.card (FormalExchange.profile A))
    (ht : TailCenters A (FormalExchange.profile A)) :
    let y := withLayers A (FormalExchange.profile A)
    ExchangeProfile A.card y ∧ LengthProfile A.card y ∧ TailProfile A.card y := by
  have hm' : Fintype.card (ZMod M) < 2^A.card := by rwa [ZMod.card]
  exact ⟨exchange_transport he (fun _ _ => rfl),
    concrete_lengths _ (unique_of_valid board.valid) board.double hn hm',
    concrete_tails board he ht⟩

end
#print axioms concrete_profiles
end FormalLayers
