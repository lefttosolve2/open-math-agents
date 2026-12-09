import OMAStatements.S_mo_468427
import Mathlib

open ArithmeticFunction LSeries

theorem OMA.solution : type_of% @OMA.S_mo_468427.main := by
  intro s hs
  have hp : LSeriesHasSum (fun n : ℕ => ((ArithmeticFunction.pow 1 n : ℕ) : ℂ))
      s (riemannZeta (s - 1)) := by
    have h := LSeriesHasSum_one (s := s - 1) (by simp; linarith)
    unfold LSeriesHasSum at h ⊢
    convert h using 1
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [term_of_ne_zero hn, term_of_ne_zero hn]
      simp [pow_apply, hn, Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn : (n : ℂ) ≠ 0)]
      <;> field_simp
  have hc := (LSeriesHasSum_zeta (s := s) (by linarith)).convolution hp
  rw [← hc.tsum_eq]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [term_of_ne_zero hn, convolution_def, ← zeta_mul_pow_eq_sigma, mul_apply]
    push_cast
    rfl
