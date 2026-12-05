import OMAStatements.S_mo_481487

lemma mo481487_key (c : ℝ) (hc : 0 < c) (a b : ℝ) :
    (∫ t in a..b, 1 / Real.sqrt (c ^ 2 + t ^ 2)) = Real.arsinh (b / c) - Real.arsinh (a / c) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t => Real.arsinh (t / c))
      (1 / Real.sqrt (c ^ 2 + t ^ 2)) t := by
    intro t
    have h1 := (Real.hasDerivAt_arsinh (t / c)).comp t ((hasDerivAt_id t).div_const c)
    have hpos : 0 < Real.sqrt (1 + (t / c) ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hsq : c ^ 2 + t ^ 2 = c ^ 2 * (1 + (t / c) ^ 2) := by
      field_simp
    have hd : 1 / Real.sqrt (c ^ 2 + t ^ 2) = (Real.sqrt (1 + (t / c) ^ 2))⁻¹ * (1 / c) := by
      rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      field_simp
    rw [hd]
    exact h1
  have hcont : Continuous (fun t : ℝ => 1 / Real.sqrt (c ^ 2 + t ^ 2)) := by
    apply Continuous.div continuous_const
    · fun_prop
    · intro t
      exact (Real.sqrt_pos.2 (by positivity)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable a b)]

theorem OMA.solution : type_of% @OMA.S_mo_481487.main := by
  intro ε hε
  have hnorm : ∀ t : ℝ, ‖(-ε : ℂ) + (t : ℂ) * Complex.I‖ = Real.sqrt (ε ^ 2 + t ^ 2) := by
    intro t
    rw [show (-ε : ℂ) = ((-ε : ℝ) : ℂ) by push_cast; rfl, Complex.norm_add_mul_I, neg_sq]
  have hA : (∫ t in (-1 : ℝ)..1, 1 / ‖(-ε : ℂ) + (t : ℂ) * Complex.I‖) =
      2 * Real.arsinh (1 / ε) := by
    simp_rw [hnorm]
    rw [mo481487_key ε hε, neg_div, Real.arsinh_neg]
    ring
  have hB : (∫ u in (-1 / ε)..(1 / ε), 1 / Real.sqrt (u ^ 2 + 1)) =
      2 * Real.arsinh (1 / ε) := by
    have h := mo481487_key 1 one_pos (-1 / ε) (1 / ε)
    simp only [one_pow, div_one] at h
    have e : (fun u : ℝ => 1 / Real.sqrt (u ^ 2 + 1)) =
        (fun u : ℝ => 1 / Real.sqrt (1 + u ^ 2)) := by
      funext u; rw [add_comm]
    rw [e, h, neg_div, Real.arsinh_neg]
    ring
  have hC : 2 * Real.arsinh (1 / ε) = 2 * Real.log (Real.sqrt (1 + 1 / ε ^ 2) + 1 / ε) := by
    rw [Real.arsinh, add_comm (1 / ε), div_pow, one_pow]
  refine ⟨hA.trans hB.symm, hB.trans hC, ?_⟩
  have hlt : 1 / ε < Real.sqrt (1 + 1 / ε ^ 2) := by
    rw [Real.lt_sqrt (by positivity), div_pow, one_pow]
    linarith
  have h2 : 2 / ε < Real.sqrt (1 + 1 / ε ^ 2) + 1 / ε := by
    have : 2 / ε = 1 / ε + 1 / ε := by ring
    rw [this]
    linarith
  have := Real.log_lt_log (by positivity) h2
  linarith
