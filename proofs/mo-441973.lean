import OMAStatements.S_mo_441973
import Mathlib

/-! Direct computation: the two partial derivatives at the origin are given by the usual rules and
both vanish; the last identity is polynomial. -/

theorem OMA.solution : type_of% @OMA.S_mo_441973.main := by
  refine ⟨by norm_num, ?_, ?_, fun x y => by ring⟩
  · have h : HasDerivAt (fun x : ℝ => (0 : ℝ) ^ 2 - x ^ 2 * (x - 1))
        ((0 : ℝ) - (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * (0 - 1) + (0 : ℝ) ^ 2 * 1)) 0 :=
      (hasDerivAt_const (0 : ℝ) ((0 : ℝ) ^ 2)).sub
        ((hasDerivAt_pow 2 (0 : ℝ)).mul ((hasDerivAt_id' (0 : ℝ)).sub_const 1))
    have e : (0 : ℝ) - (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * (0 - 1) + (0 : ℝ) ^ 2 * 1) = 0 := by
      norm_num
    rw [e] at h
    exact h
  · have h : HasDerivAt (fun y : ℝ => y ^ 2 - (0 : ℝ) ^ 2 * (0 - 1))
        (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1)) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).sub_const _
    have e : ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) = 0 := by norm_num
    rw [e] at h
    exact h
