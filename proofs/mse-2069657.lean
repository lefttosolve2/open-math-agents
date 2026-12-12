import OMAStatements.S_mse_2069657
import Mathlib

open OMA.S_mse_2069657

theorem OMA.solution : type_of% @OMA.S_mse_2069657.main := by
  constructor
  · intro a j hx heq
    have hxinv : 1 / (a * (1 - a)) ≠ 0 := one_div_ne_zero hx
    have hj : j ≠ 0 := by
      intro hj0
      apply hxinv
      rw [heq, hj0]
      norm_num
    have hmul : 432 * (1 / (a * (1 - a))) = j := by
      rw [heq]
      ring
    have hdiv : 432 / (a * (1 - a)) = j := by
      calc
        432 / (a * (1 - a)) = 432 * (1 / (a * (1 - a))) := by ring
        _ = j := hmul
    have hxj : j * (a * (1 - a)) = 432 := by
      have haux : 432 = j * (a * (1 - a)) := (div_eq_iff hx).mp hdiv
      exact haux.symm
    have hsq : (1 - 2 * a) ^ 2 = 1 - 4 * (a * (1 - a)) := by
      ring
    rw [hsq]
    apply (eq_div_iff hj).2
    nlinarith [hxj]
  · intro k hk
    set R : ℝ := Real.sqrt (4 * k ^ 2 - 1728 ^ 2) with hRdef
    have hrad : 0 ≤ 4 * k ^ 2 - 1728 ^ 2 := by
      have hk1 : 0 < -864 - k := by linarith
      have hsq : 0 ≤ (k + 864) ^ 2 := sq_nonneg (k + 864)
      nlinarith
    have hR_nonneg : 0 ≤ R := by
      rw [hRdef]
      exact Real.sqrt_nonneg _
    have hR_sq : R ^ 2 = 4 * k ^ 2 - 1728 ^ 2 := by
      rw [hRdef]
      exact Real.sq_sqrt hrad
    have hd_eq : d k = -(2 * k + R) / 1728 := by
      unfold d
      rw [← hRdef]
    have hBpos : 0 < -(2 * k) := by linarith
    have hR_lt : R < -(2 * k) := by
      have hsq_lt : R ^ 2 < (-(2 * k)) ^ 2 := by
        rw [hR_sq]
        have h1728 : (0 : ℝ) < 1728 ^ 2 := by norm_num
        nlinarith
      have habs : |R| < |-(2 * k)| := sq_lt_sq.mp hsq_lt
      simpa [abs_of_nonneg hR_nonneg, abs_of_nonneg (le_of_lt hBpos)] using habs
    have hsum_neg : 2 * k + R < 0 := by linarith
    have hpos : 0 < d k := by
      rw [hd_eq]
      exact div_pos (by linarith) (by norm_num)
    have hquad : (d k) ^ 2 + (k / 432) * d k + 1 = 0 := by
      rw [hd_eq]
      field_simp
      ring_nf
      nlinarith [hR_sq]
    have hd_ne : d k ≠ 0 := ne_of_gt hpos
    have hrec : d k + (d k)⁻¹ = -k / 432 := by
      field_simp [hd_ne]
      ring_nf
      nlinarith [hquad]
    exact ⟨hpos, hquad, hrec⟩
