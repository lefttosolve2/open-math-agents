import OMAStatements.S_mo_291318
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Real OMA.S_mo_291318

theorem OMA.solution : type_of% @OMA.S_mo_291318.main := by
  constructor
  · intro Ω _ P X B m s C hs hB hle hz hp hn h1 h2
    let d := exp (-(s^2)*m)
    have hd : 0 < d := exp_pos _
    have bound (ω : Ω) : B ω ≤ d * (tilt m s (X ω) + tilt m (-s) (X ω)) := by
      have pos (t : ℝ) : 0 < tilt m t (X ω) := exp_pos _
      by_cases h : |X ω - 2*m| < 2*s*m
      · rw [hz ω h]
        exact (mul_pos hd (add_pos (pos s) (pos (-s)))).le
      apply (hle ω).trans
      rw [abs_lt] at h
      rcases not_and_or.mp h with h | h
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pos s).le) hd.le)
        unfold d tilt
        rw [← exp_add]
        apply exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt h) hs.le]
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pos (-s)).le) hd.le)
        unfold d tilt
        rw [← exp_add]
        apply exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt h) hs.le]
    apply (integral_mono hB ((hp.add hn).const_mul d) bound).trans
    simp only [Pi.add_apply, integral_const_mul, integral_add hp hn]
    exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hd.le).trans_eq
      (by unfold d; ring)
  · intro Ω _ P A hA hmean hzero
    apply ae_all_iff.mpr
    intro n
    rcases hzero n with h | h
    · have z : (∫ ω, A n ω ∂P) = 0 := by
        calc
          _ = ∫ _ : Ω, (0 : ℝ) ∂P := integral_congr_ae h
          _ = 0 := integral_zero _ _
      exact False.elim ((hmean n).ne' z)
    · exact h.mono fun ω hn => lt_of_le_of_ne (hA n ω) (Ne.symm hn)
