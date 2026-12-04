import OMAStatements.S_mo_3699
import Mathlib

/- Multiply by `cos θ > 0`: the left side becomes `cos (φ - θ) ≤ 1`. Equality at `φ = θ` is
`cos ^ 2 + sin ^ 2 = 1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_3699.main := by
  intro θ φ hc
  constructor
  · have h1 : Real.cos φ * Real.cos θ + Real.sin φ * Real.sin θ ≤ 1 := by
      rw [← Real.cos_sub]
      exact Real.cos_le_one _
    have e : (Real.cos φ + Real.sin φ * (Real.sin θ / Real.cos θ)) * Real.cos θ =
        Real.cos φ * Real.cos θ + Real.sin φ * Real.sin θ := by
      field_simp
    rw [le_div_iff₀ hc, e]
    exact h1
  · intro hφ
    have h2 := Real.sin_sq_add_cos_sq φ
    have e : (Real.cos φ + Real.sin φ * (Real.sin φ / Real.cos φ)) * Real.cos φ =
        Real.cos φ ^ 2 + Real.sin φ ^ 2 := by
      field_simp
    rw [eq_div_iff hφ.ne', e]
    linarith
