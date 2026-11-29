import OMAStatements.S_mo_454834

/-!
# Proof of `mo-454834`

For real numbers `a, b, c, d` with `a * d - b * c = 1`, both `a ^ 2 + b ^ 2` and `c ^ 2 + d ^ 2`
are strictly positive. Rewriting the complex norms as square roots of sums of squares yields the
identity by cancellation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_454834.main := by
  intro a b c d h
  have hab : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle
    have h0 : a ^ 2 + b ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [ha, hb] at h
  have hcd : 0 < c ^ 2 + d ^ 2 := by
    by_contra hle
    have h0 : c ^ 2 + d ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have hc : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    simp [hc, hd] at h
  have hnorm : ∀ x y : ℝ, ‖(x : ℂ) * Complex.I + y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    intro x y
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [pow_two]
    ring_nf
  rw [norm_div, hnorm a b, hnorm c d, Real.sqrt_div (by positivity)]
  have h1 : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hab).ne'
  have h2 : Real.sqrt (c ^ 2 + d ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hcd).ne'
  field_simp
