import OMAStatements.S_mo_3699
import Mathlib

/-!
# Tangent certificate inequality (MathOverflow 3699)

Proves `cos φ + sin φ * (sin θ / cos θ) ≤ 1 / cos θ` for `cos θ > 0` by clearing `cos θ`
and applying `Real.cos_sub` (`cos (θ - φ) ≤ 1`), with equality when `θ = φ` and `cos φ > 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_3699.main := by
  intro θ φ hθ
  constructor
  · rw [le_div_iff₀ hθ]
    have hmul : (Real.cos φ + Real.sin φ * (Real.sin θ / Real.cos θ)) * Real.cos θ =
        Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ := by
      field_simp [hθ.ne']
    rw [hmul, ← Real.cos_sub]
    exact Real.cos_le_one _
  · intro hφ
    field_simp [hφ.ne']
    nlinarith [Real.cos_sq_add_sin_sq φ]
