import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! The Dirichlet series for the divisor count bounds the terms. -/

open LSeries

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1.H2 := by
  intro a s hs ha
  let t : ℂ := ((s.re - 1 / 2 : ℝ) : ℂ)
  let c := LSeries.convolution (1 : ℕ → ℂ) 1
  have ht : 1 < t.re := by
    simp only [t, Complex.ofReal_re]
    linarith
  have hconst := LSeriesSummable_one_iff.mpr ht
  have hc : Summable (LSeries.term c t) := hconst.convolution hconst
  refine Summable.of_norm (hc.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  by_cases hn : n = 0
  · simp [hn]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcard : c n = (n.divisorsAntidiagonal.card : ℂ) := by
    simp [c, LSeries.convolution_def]
  simp only [LSeries.norm_term_eq, hn, if_false, hcard, Complex.norm_natCast]
  have hpow : (n : ℝ) ^ (s.re - 1 / 2) =
      (n : ℝ) ^ s.re / (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_sub hn' _ _
  rw [show t.re = s.re - 1 / 2 by simp [t], hpow, div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (ha n (Nat.pos_of_ne_zero hn)) (by positivity)
