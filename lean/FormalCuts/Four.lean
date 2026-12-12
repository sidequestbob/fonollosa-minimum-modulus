import FormalCuts.Bernstein

/-! A proof-producing checker for 4-dimensional subdivision trees. -/
namespace FormalCuts.Four

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

abbrev Net := (C5 (C4 (C3 (C3 ℤ))))
noncomputable def evaluate (x y a v : ℝ) : Net →+ ℝ := (ev5 (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) x)
def positive : Net → Bool := (check5 (check4 (check3 (check3 (fun z : ℤ => decide (0 ≤ z))))))

private theorem cast_pos (z : ℤ) (h : decide (0 ≤ z) = true) :
    0 ≤ Int.castAddHom ℝ z := by
  have hz : 0 ≤ z := of_decide_eq_true h
  change 0 ≤ (z : ℝ)
  exact_mod_cast hz

inductive Tree where
  | leaf
  | cut0 (l r : Tree)
  | cut1 (l r : Tree)
  | cut2 (l r : Tree)
  | cut3 (l r : Tree)

noncomputable def verify : Tree → Net → Bool
  | .leaf, p => positive p
  | .cut0 l r, p => verify l ((half5 false) p) && verify r ((half5 true) p)
  | .cut1 l r, p => verify l ((lift5 (half4 false)) p) && verify r ((lift5 (half4 true)) p)
  | .cut2 l r, p => verify l ((lift5 (lift4 (half3 false))) p) && verify r ((lift5 (lift4 (half3 true))) p)
  | .cut3 l r, p => verify l ((lift5 (lift4 (lift3 (half3 false)))) p) && verify r ((lift5 (lift4 (lift3 (half3 true)))) p)

private theorem map0 (w y a v : ℝ) (b : Bool) (p : Net) :
    evaluate w y a v ((half5 b) p) =
    32 * evaluate (step b w) y a v p :=
  (ev5_half (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) w b) p

private theorem map1 (x w a v : ℝ) (b : Bool) (p : Net) :
    evaluate x w a v ((lift5 (half4 b)) p) =
    16 * evaluate x (step b w) a v p :=
  (ev5_lift (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) w) (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) (step b w)) (half4 b) 16 x (ev4_half (ev3 (ev3 (Int.castAddHom ℝ) v) a) w b)) p

private theorem map2 (x y w v : ℝ) (b : Bool) (p : Net) :
    evaluate x y w v ((lift5 (lift4 (half3 b))) p) =
    8 * evaluate x y (step b w) v p :=
  (ev5_lift (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) w) y) (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) (step b w)) y) (lift4 (half3 b)) 8 x (ev4_lift (ev3 (ev3 (Int.castAddHom ℝ) v) w) (ev3 (ev3 (Int.castAddHom ℝ) v) (step b w)) (half3 b) 8 y (ev3_half (ev3 (Int.castAddHom ℝ) v) w b))) p

private theorem map3 (x y a w : ℝ) (b : Bool) (p : Net) :
    evaluate x y a w ((lift5 (lift4 (lift3 (half3 b)))) p) =
    8 * evaluate x y a (step b w) p :=
  (ev5_lift (ev4 (ev3 (ev3 (Int.castAddHom ℝ) w) a) y) (ev4 (ev3 (ev3 (Int.castAddHom ℝ) (step b w)) a) y) (lift4 (lift3 (half3 b))) 8 x (ev4_lift (ev3 (ev3 (Int.castAddHom ℝ) w) a) (ev3 (ev3 (Int.castAddHom ℝ) (step b w)) a) (lift3 (half3 b)) 8 y (ev3_lift (ev3 (Int.castAddHom ℝ) w) (ev3 (Int.castAddHom ℝ) (step b w)) (half3 b) 8 a (ev3_half (Int.castAddHom ℝ) w b)))) p

theorem correct (tree : Tree) (p : Net) (h : verify tree p = true)
    (x y a v : ℝ) (h0 : 0 ≤ x) (h0' : x ≤ 1)
    (h1 : 0 ≤ y) (h1' : y ≤ 1)
    (h2 : 0 ≤ a) (h2' : a ≤ 1)
    (h3 : 0 ≤ v) (h3' : v ≤ 1) :
    0 ≤ evaluate x y a v p := by
  induction tree generalizing p x y a v with
  | leaf => exact (ev5_check (ev4_check (ev3_check (ev3_check cast_pos h3 h3') h2 h2') h1 h1') h0 h0') p h
  | cut0 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h0 h0'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 32)
      rw [← map0]
      cases b
      · exact il _ h.1 w y a v hw hw' h1 h1' h2 h2' h3 h3'
      · exact ir _ h.2 w y a v hw hw' h1 h1' h2 h2' h3 h3'
  | cut1 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h1 h1'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 16)
      rw [← map1]
      cases b
      · exact il _ h.1 x w a v h0 h0' hw hw' h2 h2' h3 h3'
      · exact ir _ h.2 x w a v h0 h0' hw hw' h2 h2' h3 h3'
  | cut2 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h2 h2'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 8)
      rw [← map2]
      cases b
      · exact il _ h.1 x y w v h0 h0' h1 h1' hw hw' h3 h3'
      · exact ir _ h.2 x y w v h0 h0' h1 h1' hw hw' h3 h3'
  | cut3 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h3 h3'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 8)
      rw [← map3]
      cases b
      · exact il _ h.1 x y a w h0 h0' h1 h1' h2 h2' hw hw'
      · exact ir _ h.2 x y a w h0 h0' h1 h1' h2 h2' hw hw'

end FormalCuts.Four
