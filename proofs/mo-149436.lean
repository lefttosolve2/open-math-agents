import OMAStatements.S_mo_149436
import Mathlib

/-!
f(x) = 3 exp(-x^2): f 0 = 3, f x ≤ 3 since exp(-x^2) ≤ 1, f' x = -6 x exp(-x^2), so f' 0 = 0 and
f'' 0 = -6; hence -6 + 0 - 3 * 1 * 2 = -12.
-/

theorem OMA.solution : type_of% @OMA.S_mo_149436.main := by
  intro f
  have hf0 : f 0 = 3 := by
    show 3 * Real.exp (-(0:ℝ) ^ 2) = 3
    simp
  have hd : ∀ x, HasDerivAt f (-6 * x * Real.exp (-x ^ 2)) x := by
    intro x
    refine (((hasDerivAt_pow 2 x).neg.exp).const_mul 3).congr_deriv ?_
    rw [show (2:ℕ) - 1 = 1 from rfl]
    push_cast
    rw [Pi.neg_apply]
    ring
  have hdf : deriv f = fun x => -6 * x * Real.exp (-x ^ 2) := funext fun x => (hd x).deriv
  have h2 : HasDerivAt (fun x : ℝ => -6 * x * Real.exp (-x ^ 2)) (-6) 0 := by
    refine (((hasDerivAt_id' (0:ℝ)).const_mul (-6)).mul
      ((hasDerivAt_pow 2 (0:ℝ)).neg.exp)).congr_deriv ?_
    simp
  refine ⟨hf0, ?_, ?_⟩
  · intro x
    show 3 * Real.exp (-x ^ 2) ≤ 3
    have h : Real.exp (-x ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    linarith
  · rw [hdf, h2.deriv, hf0]
    norm_num
