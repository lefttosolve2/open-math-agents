import OMAStatements.S_arxiv_2111_07791

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_07791.main := by
  intro x a h
  by_cases hae : a < Real.exp 1
  · exact lt_max_of_lt_left hae
  · have hae' : Real.exp 1 ≤ a := not_lt.mp hae
    apply lt_max_of_lt_right
    have he : (0:ℝ) < Real.exp 1 := Real.exp_pos 1
    have he2 : (2:ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
      linarith
    have ha0 : 0 < a := lt_of_lt_of_le he hae'
    have hla : 1 ≤ Real.log a := by
      rw [Real.le_log_iff_exp_le ha0]; exact hae'
    have key : ∀ t : ℝ, 0 < t → Real.exp 1 * Real.log t ≤ t := by
      intro t ht
      have h1 := Real.log_le_sub_one_of_pos (div_pos ht he)
      rw [Real.log_div ht.ne' he.ne', Real.log_exp] at h1
      have h2 : Real.log t ≤ t / Real.exp 1 := by linarith
      rw [le_div_iff₀ he] at h2
      linarith
    have h2 : a < x * Real.log a := by
      rwa [div_lt_iff₀ (by linarith)] at h
    have hx : Real.exp 1 < x := by
      have h1 := key a ha0
      by_contra hc
      have hc' : x ≤ Real.exp 1 := not_lt.mp hc
      have h3 : x * Real.log a ≤ Real.exp 1 * Real.log a :=
        mul_le_mul_of_nonneg_right hc' (by linarith)
      linarith
    have hx0 : 0 < x := lt_trans he hx
    have hlx : 1 < Real.log x := by
      rw [Real.lt_log_iff_exp_lt hx0]; exact hx
    by_contra hcon
    have hcon' : 2 * x * Real.log x ≤ a := not_lt.mp hcon
    have hy_e : Real.exp 1 ≤ 2 * x * Real.log x := by
      have h3 := mul_lt_mul_of_pos_left hlx hx0
      linarith
    have hy0 : 0 < 2 * x * Real.log x := lt_of_lt_of_le he hy_e
    have hanti : Real.log a / a ≤ Real.log (2 * x * Real.log x) / (2 * x * Real.log x) :=
      Real.log_div_self_antitoneOn hy_e hae' hcon'
    rw [div_le_div_iff₀ ha0 hy0] at hanti
    have h4 : 2 * x * Real.log x < x * Real.log (2 * x * Real.log x) := by
      have h5 : (2 * x * Real.log x) * a < x * Real.log (2 * x * Real.log x) * a := by
        calc (2 * x * Real.log x) * a = a * (2 * x * Real.log x) := by ring
          _ < x * Real.log a * (2 * x * Real.log x) := mul_lt_mul_of_pos_right h2 hy0
          _ = x * (Real.log a * (2 * x * Real.log x)) := by ring
          _ ≤ x * (Real.log (2 * x * Real.log x) * a) :=
              mul_le_mul_of_nonneg_left hanti hx0.le
          _ = x * Real.log (2 * x * Real.log x) * a := by ring
      exact lt_of_mul_lt_mul_right h5 ha0.le
    have h7 : 2 * Real.log x < Real.log (2 * x * Real.log x) := by
      have h6 : x * (2 * Real.log x) < x * Real.log (2 * x * Real.log x) := by
        calc x * (2 * Real.log x) = 2 * x * Real.log x := by ring
          _ < x * Real.log (2 * x * Real.log x) := h4
      exact lt_of_mul_lt_mul_left h6 hx0.le
    have h8 : x ^ 2 < 2 * x * Real.log x := by
      have h9 : Real.log (x ^ 2) < Real.log (2 * x * Real.log x) := by
        rw [Real.log_pow]; push_cast; linarith
      exact (Real.log_lt_log_iff (by positivity) hy0).mp h9
    have h10 := key x hx0
    have h11 : x < 2 * Real.log x := by
      by_contra hc
      have hc' : 2 * Real.log x ≤ x := not_lt.mp hc
      have h13 : x * (2 * Real.log x) ≤ x * x := mul_le_mul_of_nonneg_left hc' hx0.le
      nlinarith
    have h12 : 2 * Real.log x < Real.exp 1 * Real.log x :=
      mul_lt_mul_of_pos_right he2 (by linarith)
    linarith
