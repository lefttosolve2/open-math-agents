import OMAStatements.S_mo_148947

namespace OMA.P_mo_148947

open OMA.S_mo_148947

theorem solution :
    ∀ (m : ℕ) (g h : EuclideanSpace ℝ (Fin m) → ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin m)) (B c : ℝ),
      0 ≤ B → 0 < c → (∀ y, |g y| ≤ B) →
      (∀ w y, w * g (x w) + h (x w) + c * dist (x w) y ^ 2 ≤ w * g y + h y) →
      Continuous x := by
  intro m g h x B c hB hc hg hmin
  rw [Metric.continuous_iff]
  intro w ε hε
  refine ⟨c * ε ^ 2 / (B + 1), by positivity, fun w' hw' => ?_⟩
  have h1 := hmin w (x w')
  have h2 := hmin w' (x w)
  rw [dist_comm (x w') (x w)] at h2
  have hsum : 2 * c * dist (x w) (x w') ^ 2 ≤ (w - w') * (g (x w') - g (x w)) := by linarith
  have hgb : |g (x w') - g (x w)| ≤ 2 * B := by
    calc |g (x w') - g (x w)| ≤ |g (x w')| + |g (x w)| := abs_sub _ _
      _ ≤ B + B := add_le_add (hg _) (hg _)
      _ = 2 * B := by ring
  have hprod : (w - w') * (g (x w') - g (x w)) ≤ |w' - w| * (2 * B) := by
    calc (w - w') * (g (x w') - g (x w))
        ≤ |(w - w') * (g (x w') - g (x w))| := le_abs_self _
      _ = |w' - w| * |g (x w') - g (x w)| := by rw [abs_mul, abs_sub_comm]
      _ ≤ |w' - w| * (2 * B) := mul_le_mul_of_nonneg_left hgb (abs_nonneg _)
  rw [Real.dist_eq] at hw'
  have hlt : |w' - w| * (2 * B) < 2 * c * ε ^ 2 := by
    have hB1 : 0 < B + 1 := by linarith
    have hmul : |w' - w| * (B + 1) < c * ε ^ 2 := (lt_div_iff₀ hB1).mp hw'
    nlinarith [abs_nonneg (w' - w)]
  have hsq : dist (x w') (x w) ^ 2 < ε ^ 2 := by
    rw [dist_comm]
    nlinarith
  nlinarith [dist_nonneg (x := x w') (y := x w)]

end OMA.P_mo_148947

theorem OMA.solution : type_of% @OMA.S_mo_148947.main := OMA.P_mo_148947.solution
