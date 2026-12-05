import OMAStatements.S_mo_236687
import Mathlib

/-!
# Proof of OMA.S_mo_236687.main

We verify the four properties of the standard `U(1)`-action on `ℂ` with moment map
`(x^2 + y^2) / 2`:
1. `(x^2 + y^2) / 2 = 0` iff `x = 0` and `y = 0`.
2. Any nonzero `z : ℂ` has trivial stabilizer under multiplication.
3. `-1 : ℂ` has unit norm, differs from `1`, and fixes `0`.
4. The directional derivative of `t ↦ ((x + t*v)^2 + (y + t*w)^2) / 2` at `0` is
   `x*v + y*w`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236687.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      have hx2 : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy2 : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact ⟨sq_eq_zero_iff.mp hx2, sq_eq_zero_iff.mp hy2⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  · intro g z hz hgz
    exact mul_right_cancel₀ hz (by simpa using hgz)
  · refine ⟨(-1 : ℂ), ?_, ?_, ?_⟩
    · simp
    · norm_num
    · simp
  · intro x y v w
    have hx : HasDerivAt (fun t : ℝ => x + t * v) v 0 := by
      have h := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).mul_const v)
      rwa [zero_add, one_mul] at h
    have hy : HasDerivAt (fun t : ℝ => y + t * w) w 0 := by
      have h := (hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id (0 : ℝ)).mul_const w)
      rwa [zero_add, one_mul] at h
    have hsum := (hx.pow 2).add (hy.pow 2)
    have hdiv := hsum.div_const (2 : ℝ)
    exact hdiv.congr_deriv (by simp; ring)
