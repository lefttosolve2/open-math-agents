import OMAStatements.S_mo_149436
import Mathlib

open OMA.S_mo_149436

theorem OMA.solution : type_of% @OMA.S_mo_149436.main := by
  intro f
  have h1 : ∀ x, HasDerivAt f (-6 * x * Real.exp (-x^2)) x := by
    intro x
    exact (((hasDerivAt_pow 2 x).neg.exp).const_mul 3).congr_deriv
      (by simp only [Pi.neg_apply, show (2:ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)
  have hd : deriv f = fun x => -6 * x * Real.exp (-x^2) := funext fun x => (h1 x).deriv
  have h2 : HasDerivAt (fun x : ℝ => -6 * x * Real.exp (-x^2)) (-6) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_mul (-6)).mul ((hasDerivAt_pow 2 (0:ℝ)).neg.exp)
    exact this.congr_deriv (by simp)
  refine ⟨by simp [f], fun x => ?_, ?_⟩
  · simp only [f]
    have : Real.exp (-x^2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    linarith
  · rw [hd, h2.deriv]
    simp [f]
    norm_num
