import OMAStatements.S_mo_417156
import Mathlib

/-!
# Proof for MO 417156: Derivatives and unit norm of normalized Euclidean curve

For differentiable `x, y : ℝ → ℝ` with `0 < (x t)^2 + (y t)^2`, computes the derivative of
`s ↦ √((x s)^2 + (y s)^2)` and applies `HasDerivAt.div` to both components of the unit tangent
vector `(x/r, y/r)`.
-/

/-- Proof of `OMA.S_mo_417156.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_417156.main := by
  intro x y t dx dy hx hy hpos
  dsimp only
  set r : ℝ := Real.sqrt (x t ^ 2 + y t ^ 2)
  set dr : ℝ := (2 * x t * dx + 2 * y t * dy) / (2 * r)
  have hsum : HasDerivAt (fun s => x s ^ 2 + y s ^ 2) (2 * x t * dx + 2 * y t * dy) t := by
    have hx2 : HasDerivAt (fun s => x s ^ 2) (2 * x t * dx) t :=
      (by norm_num : ((2 : ℕ) : ℝ) * x t ^ (2 - 1) * dx = 2 * x t * dx) ▸
        ((hasDerivAt_pow 2 (x t)).comp t hx)
    have hy2 : HasDerivAt (fun s => y s ^ 2) (2 * y t * dy) t :=
      (by norm_num : ((2 : ℕ) : ℝ) * y t ^ (2 - 1) * dy = 2 * y t * dy) ▸
        ((hasDerivAt_pow 2 (y t)).comp t hy)
    exact hx2.add hy2
  have hr : HasDerivAt (fun s => Real.sqrt (x s ^ 2 + y s ^ 2)) dr t :=
    hsum.sqrt (ne_of_gt hpos)
  have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  refine ⟨hx.div hr hr_ne, hy.div hr hr_ne, ?_⟩
  have hsq : r ^ 2 = x t ^ 2 + y t ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  field_simp [hr_ne]
  linarith [hsq]
