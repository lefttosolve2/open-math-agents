import OMAStatements.S_mo_148947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_148947.main := by
  intro m g h x B c hB hc hg hmin
  -- Key estimate: c * d(x w, x w')^2 ≤ B * |w - w'|.
  have key : ∀ w w' : ℝ, c * dist (x w) (x w') ^ 2 ≤ B * |w - w'| := by
    intro w w'
    have h1 := hmin w (x w')
    have h2 := hmin w' (x w)
    rw [dist_comm (x w') (x w)] at h2
    have hg1 := abs_le.mp (hg (x w))
    have hg2 := abs_le.mp (hg (x w'))
    have h4 : |g (x w') - g (x w)| ≤ 2 * B := by
      rw [abs_le]
      constructor <;> linarith [hg1.1, hg1.2, hg2.1, hg2.2]
    have h3 : (w - w') * (g (x w') - g (x w)) ≤ |(w - w') * (g (x w') - g (x w))| :=
      le_abs_self _
    rw [abs_mul] at h3
    have habs : (w - w') * (g (x w') - g (x w)) ≤ |w - w'| * (2 * B) :=
      le_trans h3 (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
    nlinarith [habs, h1, h2]
  rw [Metric.continuous_iff]
  intro w ε hε
  have hB1 : 0 < B + 1 := by linarith
  have hδ : 0 < c * ε ^ 2 / (B + 1) := by positivity
  refine ⟨c * ε ^ 2 / (B + 1), hδ, ?_⟩
  intro w' hw'
  rw [Real.dist_eq] at hw'
  have hk := key w' w
  have h5 : B * |w' - w| ≤ B * (c * ε ^ 2 / (B + 1)) :=
    mul_le_mul_of_nonneg_left hw'.le hB
  have h6 : (B + 1) * (c * ε ^ 2 / (B + 1)) = c * ε ^ 2 := by
    field_simp
  have h7 : c * dist (x w') (x w) ^ 2 < c * ε ^ 2 := by nlinarith
  have h8 : dist (x w') (x w) ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left h7 hc.le
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h8
