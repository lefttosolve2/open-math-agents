import OMAStatements.S_mo_148947
import Mathlib

/-!
Adding the growth inequality at weight `w` tested at `x w'` to the one at `w'` tested at `x w`
gives `2 c dist (x w) (x w') ^ 2 ≤ (w - w') (g (x w') - g (x w)) ≤ 2 B |w - w'|`. So the minimizer
is Hölder continuous of exponent one half.
-/

theorem OMA.solution : type_of% @OMA.S_mo_148947.main := by
  intro m g h x B c hB hc hg hmin
  have key : ∀ w w' : ℝ, c * dist (x w) (x w') ^ 2 ≤ B * |w - w'| := by
    intro w w'
    have h1 := hmin w (x w')
    have h2 := hmin w' (x w)
    rw [dist_comm] at h2
    have ha : |g (x w') - g (x w)| ≤ 2 * B := by
      have h4 := abs_le.mp (hg (x w))
      have h5 := abs_le.mp (hg (x w'))
      exact abs_le.mpr ⟨by linarith [h4.1, h4.2, h5.1, h5.2], by linarith [h4.1, h4.2, h5.1, h5.2]⟩
    have h3 : (w - w') * (g (x w') - g (x w)) ≤ |w - w'| * (2 * B) :=
      calc (w - w') * (g (x w') - g (x w)) ≤ |(w - w') * (g (x w') - g (x w))| := le_abs_self _
        _ = |w - w'| * |g (x w') - g (x w)| := abs_mul _ _
        _ ≤ |w - w'| * (2 * B) := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    nlinarith [h1, h2, h3]
  rw [Metric.continuous_iff]
  intro w ε hε
  have hB1 : 0 < B + 1 := by linarith
  refine ⟨c * ε ^ 2 / (B + 1), by positivity, fun w' hw' => ?_⟩
  have hk := key w' w
  rw [Real.dist_eq] at hw'
  have h7 : |w' - w| * (B + 1) < c * ε ^ 2 := (lt_div_iff₀ hB1).mp hw'
  have h6 : B * |w' - w| < c * ε ^ 2 := by
    nlinarith [abs_nonneg (w' - w)]
  have h8 : c * dist (x w') (x w) ^ 2 < c * ε ^ 2 := lt_of_le_of_lt hk h6
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left h8 hc.le)
