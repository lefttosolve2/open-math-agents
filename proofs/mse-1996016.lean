import OMAStatements.S_mse_1996016
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1996016.main := by
  intro x y hx hy
  have key : ∀ a b : ℝ, 0 < a → 0 < b → a + b ≤ a ^ 2 / b + b ^ 2 / a := by
    intro a b ha hb
    have ha' : a ≠ 0 := ha.ne'
    have hb' : b ≠ 0 := hb.ne'
    have e : a ^ 2 / b + b ^ 2 / a - (a + b) = (a + b) * (a - b) ^ 2 / (a * b) := by
      first | (field_simp; ring) | field_simp
    have h : 0 ≤ (a + b) * (a - b) ^ 2 / (a * b) := by positivity
    linarith
  have h := key (Real.sqrt x) (Real.sqrt y) (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy)
  rwa [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le] at h
