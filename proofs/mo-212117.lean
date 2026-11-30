import OMAStatements.S_mo_212117

open PowerSeries

open OMA.S_mo_212117

theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by
  intro p₂ p₁ p₀ q₂ q₁ q₀ A B F hB hF hp hq a b c d
  rw [← hF] at hp
  simp only [D] at hq
  simp only [D, Derivation.leibniz, smul_eq_mul, map_add] at hp
  have ha : a * B + b * D B = 0 := by
    dsimp only [a, b, D]
    linear_combination (q₂ : ℝ⟦X⟧) * hp - (p₂ : ℝ⟦X⟧) * F * hq
  have hda := congrArg (fun f : ℝ⟦X⟧ => D f) ha
  simp only [D, map_add, Derivation.leibniz, smul_eq_mul, map_zero] at hda
  have hc : c * B + d * D B = 0 := by
    dsimp only [c, d, D]
    linear_combination (q₂ : ℝ⟦X⟧) * hda - b * hq
  have hdet : (a * d - b * c) * B = 0 := by
    linear_combination d * ha - b * hc
  exact (mul_eq_zero.mp hdet).resolve_right hB
