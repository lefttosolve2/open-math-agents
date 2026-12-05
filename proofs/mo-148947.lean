import OMAStatements.S_mo_148947

/-!
# Proof of MathOverflow 148947

Assume `|g(y)| ≤ B` globally and that `x(w)` satisfies the uniform quadratic growth condition
`w * g(x(w)) + h(x(w)) + c * dist(x(w), y)^2 ≤ w * g(y) + h(y)` with `c > 0`.
Evaluating at `(w, x(w₀))` and `(w₀, x(w))` and summing eliminates `h` and yields
`2 * c * dist(x(w), x(w₀))^2 ≤ (w₀ - w) * (g(x(w)) - g(x(w₀))) ≤ 2 * B * |w - w₀|`,
showing `x` is 1/2-Hölder continuous and hence continuous.
-/

theorem OMA.solution : type_of% @OMA.S_mo_148947.main := by
  intro m g h x B c hB hc hg hmin
  refine Metric.continuous_iff.mpr ?_
  intro w₀ ε hε
  refine ⟨(c * ε ^ 2) / (B + 1), div_pos (mul_pos hc (sq_pos_of_pos hε)) (by linarith), ?_⟩
  intro w hw
  have h1 := hmin w (x w₀)
  have h2 := hmin w₀ (x w)
  rw [dist_comm (x w₀) (x w)] at h2
  have hquad : 2 * c * dist (x w) (x w₀) ^ 2 ≤ (w₀ - w) * (g (x w) - g (x w₀)) := by
    linarith
  have hgdiff : |g (x w) - g (x w₀)| ≤ 2 * B := by
    calc |g (x w) - g (x w₀)| ≤ |g (x w)| + |g (x w₀)| := abs_sub _ _
      _ ≤ B + B := add_le_add (hg (x w)) (hg (x w₀))
      _ = 2 * B := by ring
  have hwdist : |w₀ - w| = dist w w₀ := by
    rw [abs_sub_comm, Real.dist_eq]
  have hrhs : (w₀ - w) * (g (x w) - g (x w₀)) ≤ dist w w₀ * (2 * B) := by
    calc (w₀ - w) * (g (x w) - g (x w₀))
        ≤ |(w₀ - w) * (g (x w) - g (x w₀))| := le_abs_self _
      _ = |w₀ - w| * |g (x w) - g (x w₀)| := abs_mul _ _
      _ = dist w w₀ * |g (x w) - g (x w₀)| := by rw [hwdist]
      _ ≤ dist w w₀ * (2 * B) := mul_le_mul_of_nonneg_left hgdiff dist_nonneg
  have hbound : dist w w₀ * (2 * B) ≤ ((c * ε ^ 2) / (B + 1)) * (2 * B) :=
    mul_le_mul_of_nonneg_right hw.le (by positivity)
  have hgap : ((c * ε ^ 2) / (B + 1)) * (2 * B) < 2 * c * ε ^ 2 := by
    have hdiff_pos : 0 < 2 * c * ε ^ 2 - ((c * ε ^ 2) / (B + 1)) * (2 * B) := by
      have hid : 2 * c * ε ^ 2 - ((c * ε ^ 2) / (B + 1)) * (2 * B) =
          (2 * c * ε ^ 2) / (B + 1) := by
        have hB1 : B + 1 ≠ 0 := by linarith
        field_simp [hB1]
        ring
      rw [hid]
      exact div_pos (by positivity) (by linarith)
    linarith
  have hsq : dist (x w) (x w₀) ^ 2 < ε ^ 2 := by
    have h2c : 2 * c * dist (x w) (x w₀) ^ 2 < 2 * c * ε ^ 2 := by linarith
    nlinarith
  nlinarith [dist_nonneg (x := x w) (y := x w₀)]
