import OMAStatements.S_arxiv_2003_10911

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10911.main := by
  intro n q hq
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.exp (-(2 * x)) ≤ 1 - x := by
    intro x h0 h1
    have h2 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h3 : (1 + x) ^ 2 ≤ Real.exp (2 * x) := by
      have : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (by linarith) h2 2
    have h4 : 1 ≤ (1 - x) * (1 + x) ^ 2 := by nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]
    have h5 : (1 - x) * (1 + x) ^ 2 ≤ (1 - x) * Real.exp (2 * x) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    rw [Real.exp_neg]
    have hp := Real.exp_pos (2 * x)
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith
  have step : ∀ q : ℕ, 2 * q ≤ n →
      (n : ℝ) ^ q * Real.exp (-((q : ℝ) * (q - 1) / n)) ≤ (n.descFactorial q : ℝ) := by
    intro q
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro h
      have ih := ih (by omega)
      have hnpos : (0 : ℝ) < n := by
        have : 0 < n := by omega
        exact_mod_cast this
      have hqn : (q : ℝ) ≤ n := by exact_mod_cast (by omega : q ≤ n)
      have hx := key ((q : ℝ) / n) (by positivity) (by
        rw [div_le_iff₀ hnpos]
        have : (2 * (q + 1) : ℝ) ≤ n := by exact_mod_cast h
        linarith)
      rw [Nat.descFactorial_succ]
      push_cast
      rw [Nat.cast_sub (by omega)]
      have e : Real.exp (-(((q : ℝ) + 1) * (((q : ℝ) + 1) - 1) / n)) =
          Real.exp (-((q : ℝ) * (q - 1) / n)) * Real.exp (-(2 * ((q : ℝ) / n))) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
      have hsub : ((n : ℝ) - q) = n * (1 - q / n) := by field_simp
      have hpos := Real.exp_pos (-((q : ℝ) * (q - 1) / n))
      rw [mul_comm ((n : ℝ) - q)]
      calc (n : ℝ) ^ (q + 1) * Real.exp (-(((q : ℝ) + 1) * (((q : ℝ) + 1) - 1) / n))
          = ((n : ℝ) ^ q * Real.exp (-((q : ℝ) * (q - 1) / n))) *
              (n * Real.exp (-(2 * ((q : ℝ) / n)))) := by rw [e]; ring
        _ ≤ (n.descFactorial q : ℝ) * ((n : ℝ) - q) := by
            rw [hsub]
            exact mul_le_mul ih (mul_le_mul_of_nonneg_left hx hn) (by positivity) (by positivity)
  refine ⟨mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (by positivity), ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (step q hq)
    have : (q : ℝ) * (q - 1) ≤ (q : ℝ) ^ 2 := by nlinarith
    have := div_le_div_of_nonneg_right this hn
    linarith
  · exact_mod_cast Nat.descFactorial_le_pow n q
