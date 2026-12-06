import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R3
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_gallagher_R3.H3 := by
  unfold OMA.R_Erdos10_erdos_10_variants_gallagher_R3.H3
  intro C ε hC hε
  rcases hC.eq_or_lt with rfl | _
  · refine ⟨1, le_rfl, ?_⟩
    rw [mul_zero, zero_mul, zero_mul, zero_div]
    exact hε.le
  · have hlog : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (nhds 0) :=
      (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
    have hmul : Tendsto (fun k : ℕ => (2 : ℝ) * (k : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (two_pos : 0 < (2 : ℝ)) tendsto_natCast_atTop_atTop
    have hcomp :
        Tendsto (fun k : ℕ => Real.log (2 * (k : ℝ)) ^ 2 / (2 * (k : ℝ))) atTop (nhds 0) :=
      Tendsto.comp hlog hmul
    have hscaled :
        Tendsto (fun k : ℕ => (2 : ℝ) * (Real.log (2 * (k : ℝ)) ^ 2 / (2 * (k : ℝ))))
          atTop (nhds ((2 : ℝ) * 0)) :=
      Tendsto.const_mul (2 : ℝ) hcomp
    have hdiv : Tendsto (fun k : ℕ => Real.log (2 * (k : ℝ)) ^ 2 / (k : ℝ)) atTop (nhds 0) := by
      rw [mul_zero] at hscaled
      refine Tendsto.congr ?_ hscaled
      intro _
      rw [← mul_div_assoc, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    have hconst :
        Tendsto
          (fun k : ℕ =>
            (8 * C * (Real.log 2) ^ 2) * (Real.log (2 * (k : ℝ)) ^ 2 / (k : ℝ)))
          atTop (nhds ((8 * C * (Real.log 2) ^ 2) * 0)) :=
      Tendsto.const_mul (8 * C * (Real.log 2) ^ 2) hdiv
    have hmain :
        Tendsto
          (fun k : ℕ =>
            8 * C * (Real.log (2 * (k : ℝ))) ^ 2 * (Real.log 2) ^ 2 / (k : ℝ))
          atTop (nhds 0) := by
      rw [mul_zero] at hconst
      refine Tendsto.congr ?_ hconst
      intro k
      rw [← mul_div_assoc]
      exact congrArg (fun t => t / (k : ℝ)) (by ring)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hmain) ε hε
    refine ⟨max N 1, le_max_right _ _, ?_⟩
    have hlt := hN (max N 1) (le_max_left _ _)
    rw [Real.dist_0_eq_abs] at hlt
    exact le_of_lt (lt_of_le_of_lt (le_abs_self _) hlt)
