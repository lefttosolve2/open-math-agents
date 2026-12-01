import OMAStatements.S_arxiv_2111_07791

/-!
Proof. If `a < e` we are done. Otherwise `L = log a ≥ 1`. From `log t ≤ t / e` (for `t > 0`) we get
`L = 2 log √a ≤ 2√a / e ≤ √a`, so `y = a / L ≥ √a > 1`, and `log L ≤ L / e ≤ L / 2`. Since
`t ↦ t log t` is increasing on `[1, ∞)` and `y < x`,
`2 x log x > 2 y log y = 2a (L - log L) / L ≥ a`.
-/

lemma pf5_log_le (t : ℝ) (ht : 0 < t) : Real.log t ≤ t / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht (Real.exp_pos 1))
  rw [Real.log_div ht.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_07791.main := by
  intro x a h
  by_cases ha : a < Real.exp 1
  · exact lt_max_of_lt_left ha
  push_neg at ha
  apply lt_max_of_lt_right
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have he1 : (1 : ℝ) < Real.exp 1 := by linarith
  have ha0 : 0 < a := by linarith
  set L := Real.log a with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ha
  have hL0 : 0 < L := by linarith
  set s := Real.sqrt a with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 ha0
  have hss : s * s = a := Real.mul_self_sqrt ha0.le
  have hLs : L ≤ s := by
    have h1 : L = 2 * Real.log s := by
      rw [hL, ← hss, Real.log_mul hs0.ne' hs0.ne']; ring
    have h2 := pf5_log_le s hs0
    have h3 : 2 * (s / Real.exp 1) ≤ s := by
      rw [mul_div_assoc', div_le_iff₀ (Real.exp_pos 1)]; nlinarith
    linarith
  have hs1 : 1 < s := by
    by_contra hc; push_neg at hc
    have : a ≤ 1 := by nlinarith
    linarith
  set y := a / L with hy
  have hyx : y < x := h
  have hys : s ≤ y := by
    rw [hy, le_div_iff₀ hL0, ← hss]; nlinarith
  have hy1 : 1 < y := lt_of_lt_of_le hs1 hys
  have hy0 : 0 < y := by linarith
  have hx1 : 1 < x := lt_trans hy1 hyx
  have hlogy : Real.log y = L - Real.log L := by
    rw [hy, Real.log_div ha0.ne' hL0.ne']
  have hlogL : Real.log L ≤ L / 2 := by
    have := pf5_log_le L hL0
    have h3 : L / Real.exp 1 ≤ L / 2 := div_le_div_of_nonneg_left hL0.le (by norm_num) he2
    linarith
  have hmono : y * Real.log y < x * Real.log x := by
    have hlx : Real.log y < Real.log x := Real.log_lt_log hy0 hyx
    have hly0 : 0 < Real.log y := Real.log_pos hy1
    nlinarith
  have hkey : a ≤ 2 * (y * Real.log y) := by
    rw [hlogy, hy]
    have : a / L * (L - Real.log L) = a - a * (Real.log L / L) := by
      field_simp
    rw [this]
    have h4 : Real.log L / L ≤ 1 / 2 := by
      rw [div_le_iff₀ hL0]; linarith
    nlinarith
  linarith
