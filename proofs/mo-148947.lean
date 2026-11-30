import OMAStatements.S_mo_148947

theorem OMA.solution : type_of% @OMA.S_mo_148947.main := by
  intro m g h x B c hB hc hg hmin
  apply Metric.continuous_iff.2
  intro w ε hε
  let δ := c * ε ^ 2 / (B + 1)
  have hden : 0 < B + 1 := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro v hv
  rw [Real.dist_eq] at hv
  have h₁ := hmin w (x v)
  have h₂ := hmin v (x w)
  rw [dist_comm (x w) (x v)] at h₁
  have hgrowth : 2 * (c * dist (x v) (x w) ^ 2) ≤
      (v - w) * (g (x w) - g (x v)) := by linarith
  have hbound : |g (x w) - g (x v)| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [hg (x w), hg (x v)])
  have huv : (v - w) * (g (x w) - g (x v)) ≤ 2 * (|v - w| * B) := by
    calc
      _ ≤ |(v - w) * (g (x w) - g (x v))| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul]
        simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hbound (abs_nonneg (v - w))
  have hsmall : |v - w| * B < c * ε ^ 2 :=
    calc
      _ ≤ |v - w| * (B + 1) := by gcongr; linarith
      _ < _ := (lt_div_iff₀ hden).1 hv
  by_contra! hlarge
  have hsq : ε ^ 2 ≤ dist (x v) (x w) ^ 2 := by gcongr
  have hmul := mul_le_mul_of_nonneg_left hsq hc.le
  linarith
