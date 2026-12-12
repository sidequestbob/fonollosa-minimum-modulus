import FormalLayers.Cases06to19
import FormalLayers.Cases20to34
import FormalLayers.Cases35to45
import FormalLayers.Cases46to55
import FormalLayers.Cases56to65
import FormalLayers.Cases66to73
import FormalLayers.Cases74to80
import FormalLayers.Cases81to85
import FormalLayers.Cases86to90
import FormalLayers.Cases91to95
import FormalLayers.Cases96to99
import Mathlib.Tactic.IntervalCases

/-! Conditional finite part. The hypothesis Profile is exactly the normalized
linear system, supplied as sparse columns in Profile.lean and Layers.lean.
The theorem takes no assumptions about any numerical certificate. -/

namespace FormalLayers

set_option maxHeartbeats 3000000

theorem impossible (n : ℕ) (h₁ : 6 ≤ n) (h₂ : n ≤ 99) : ∀ x, ¬Profile n x := by
  interval_cases n
  · exact case06
  · exact case07
  · exact case08
  · exact case09
  · exact case10
  · exact case11
  · exact case12
  · exact case13
  · exact case14
  · exact case15
  · exact case16
  · exact case17
  · exact case18
  · exact case19
  · exact case20
  · exact case21
  · exact case22
  · exact case23
  · exact case24
  · exact case25
  · exact case26
  · exact case27
  · exact case28
  · exact case29
  · exact case30
  · exact case31
  · exact case32
  · exact case33
  · exact case34
  · exact case35
  · exact case36
  · exact case37
  · exact case38
  · exact case39
  · exact case40
  · exact case41
  · exact case42
  · exact case43
  · exact case44
  · exact case45
  · exact case46
  · exact case47
  · exact case48
  · exact case49
  · exact case50
  · exact case51
  · exact case52
  · exact case53
  · exact case54
  · exact case55
  · exact case56
  · exact case57
  · exact case58
  · exact case59
  · exact case60
  · exact case61
  · exact case62
  · exact case63
  · exact case64
  · exact case65
  · exact case66
  · exact case67
  · exact case68
  · exact case69
  · exact case70
  · exact case71
  · exact case72
  · exact case73
  · exact case74
  · exact case75
  · exact case76
  · exact case77
  · exact case78
  · exact case79
  · exact case80
  · exact case81
  · exact case82
  · exact case83
  · exact case84
  · exact case85
  · exact case86
  · exact case87
  · exact case88
  · exact case89
  · exact case90
  · exact case91
  · exact case92
  · exact case93
  · exact case94
  · exact case95
  · exact case96
  · exact case97
  · exact case98
  · exact case99

#print axioms impossible
end FormalLayers
