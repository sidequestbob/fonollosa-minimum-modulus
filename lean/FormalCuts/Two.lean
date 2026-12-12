import FormalCuts.Bernstein

/-! A proof-producing checker for 2-dimensional subdivision trees. -/
namespace FormalCuts.Two

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

abbrev Net := (C6 (C6 ℤ))
noncomputable def evaluate (x y : ℝ) : Net →+ ℝ := (ev6 (ev6 (Int.castAddHom ℝ) y) x)
def positive : Net → Bool := (check6 (check6 (fun z : ℤ => decide (0 ≤ z))))

private theorem cast_pos (z : ℤ) (h : decide (0 ≤ z) = true) :
    0 ≤ Int.castAddHom ℝ z := by
  have hz : 0 ≤ z := of_decide_eq_true h
  change 0 ≤ (z : ℝ)
  exact_mod_cast hz

inductive Tree where
  | leaf
  | cut0 (l r : Tree)
  | cut1 (l r : Tree)

def verify : Tree → Net → Bool
  | .leaf, p => positive p
  | .cut0 l r, p => verify l ((half6 false) p) && verify r ((half6 true) p)
  | .cut1 l r, p => verify l ((lift6 (half6 false)) p) && verify r ((lift6 (half6 true)) p)

private theorem map0 (w y : ℝ) (b : Bool) (p : Net) :
    evaluate w y ((half6 b) p) =
    64 * evaluate (step b w) y p :=
  (ev6_half (ev6 (Int.castAddHom ℝ) y) w b) p

private theorem map1 (x w : ℝ) (b : Bool) (p : Net) :
    evaluate x w ((lift6 (half6 b)) p) =
    64 * evaluate x (step b w) p :=
  (ev6_lift (ev6 (Int.castAddHom ℝ) w) (ev6 (Int.castAddHom ℝ) (step b w)) (half6 b) 64 x (ev6_half (Int.castAddHom ℝ) w b)) p

theorem correct (tree : Tree) (p : Net) (h : verify tree p = true)
    (x y : ℝ) (h0 : 0 ≤ x) (h0' : x ≤ 1)
    (h1 : 0 ≤ y) (h1' : y ≤ 1) :
    0 ≤ evaluate x y p := by
  induction tree generalizing p x y with
  | leaf => exact (ev6_check (ev6_check cast_pos h1 h1') h0 h0') p h
  | cut0 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h0 h0'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 64)
      rw [← map0]
      cases b
      · exact il _ h.1 w y hw hw' h1 h1'
      · exact ir _ h.2 w y hw hw' h1 h1'
  | cut1 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h1 h1'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 64)
      rw [← map1]
      cases b
      · exact il _ h.1 x w h0 h0' hw hw'
      · exact ir _ h.2 x w h0 h0' hw hw'

end FormalCuts.Two
