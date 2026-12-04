import OMAStatements.S_arxiv_1903_08779

open Real Complex

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_08779.main := by
  intro τ hτ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx_pos : 0 < 2 * Real.pi * τ.im := by positivity
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  set r : ℝ := Real.exp (-(2 * Real.pi * τ.im))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq_norm : ‖q‖ = r := by
    simp only [q, r, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have hq_lt : ‖q‖ < 1 := hq_norm.symm ▸ hr_lt
  have hmult : Multipliable (fun n : ℕ => 1 - q ^ (n + 1)) :=
    ModularForm.multipliable_one_sub_pow hq_lt
  have hlim_lhs :
      Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, ‖1 - q ^ (n + 1)‖)
        Filter.atTop (nhds ‖∏' n : ℕ, (1 - q ^ (n + 1))‖) := by
    have h1 := hmult.hasProd.comp Filter.tendsto_finset_range
    have h2 := (continuous_norm.continuousAt.tendsto).comp h1
    simpa only [Function.comp_def, norm_prod] using h2
  have hsum : Summable (fun n : ℕ => r ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (le_of_lt hr_pos) hr_lt)
  have hlim_rhs :
      Filter.Tendsto (fun N : ℕ => Real.exp (∑ n ∈ Finset.range N, r ^ (n + 1)))
        Filter.atTop (nhds (Real.exp (∑' n : ℕ, r ^ (n + 1)))) :=
    (Real.continuous_exp.continuousAt.tendsto).comp hsum.hasSum.tendsto_sum_nat
  have hfin : ∀ N : ℕ,
      ∏ n ∈ Finset.range N, ‖1 - q ^ (n + 1)‖ ≤
        Real.exp (∑ n ∈ Finset.range N, r ^ (n + 1)) := by
    intro N
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun n _ => norm_nonneg _) (fun n _ => ?_)
    calc ‖1 - q ^ (n + 1)‖
        ≤ ‖(1 : ℂ)‖ + ‖q ^ (n + 1)‖ := norm_sub_le _ _
      _ = 1 + r ^ (n + 1) := by rw [norm_one, norm_pow, hq_norm]
      _ = r ^ (n + 1) + 1 := add_comm _ _
      _ ≤ Real.exp (r ^ (n + 1)) := Real.add_one_le_exp _
  have hprod_le : ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ≤ Real.exp (∑' n : ℕ, r ^ (n + 1)) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall hfin)
  have htsum_eq : ∑' n : ℕ, r ^ (n + 1) = r / (1 - r) := by
    have hpow : (fun n : ℕ => r ^ (n + 1)) = (fun n : ℕ => r * r ^ n) := by
      ext n
      rw [pow_succ']
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hr_pos) hr_lt, div_eq_mul_inv]
  have htsum_le : ∑' n : ℕ, r ^ (n + 1) ≤ 1 / (2 * Real.pi * τ.im) := by
    rw [htsum_eq]
    have h1 : 2 * Real.pi * τ.im + 1 ≤ Real.exp (2 * Real.pi * τ.im) :=
      Real.add_one_le_exp (2 * Real.pi * τ.im)
    have h2 : r * (2 * Real.pi * τ.im + 1) ≤ 1 := by
      calc r * (2 * Real.pi * τ.im + 1)
          ≤ r * Real.exp (2 * Real.pi * τ.im) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hr_pos)
        _ = Real.exp (-(2 * Real.pi * τ.im) + 2 * Real.pi * τ.im) := by
            simp only [r, ← Real.exp_add]
        _ = 1 := by simp
    rw [div_le_div_iff₀ (by linarith) hx_pos]
    linarith
  have hq24 : ‖Function.Periodic.qParam 24 τ‖ = Real.exp (-(Real.pi * τ.im / 12)) := by
    simp only [Function.Periodic.qParam, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have heta_eq :
      ‖ModularForm.eta τ‖ =
        Real.exp (-(Real.pi * τ.im / 12)) * ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ := by
    rw [ModularForm.eta, norm_mul, hq24]
    simp_rw [ModularForm.eta_q_eq_pow]
    rfl
  have heta_le :
      ‖ModularForm.eta τ‖ ≤ Real.exp (-(Real.pi * τ.im / 12) + 1 / (2 * Real.pi * τ.im)) := by
    rw [heta_eq, Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (hprod_le.trans (Real.exp_le_exp.mpr htsum_le)) (Real.exp_nonneg _)
  have heta_pos : 0 < ‖ModularForm.eta τ‖ :=
    norm_pos_iff.mpr (ModularForm.eta_ne_zero hτ)
  have hlog_eta : Real.log ‖ModularForm.eta τ‖ ≤ -(Real.pi * τ.im / 12) + 1 / (2 * Real.pi * τ.im) := by
    calc Real.log ‖ModularForm.eta τ‖
        ≤ Real.log (Real.exp (-(Real.pi * τ.im / 12) + 1 / (2 * Real.pi * τ.im))) :=
          Real.log_le_log heta_pos heta_le
      _ = -(Real.pi * τ.im / 12) + 1 / (2 * Real.pi * τ.im) := Real.log_exp _
  have hlog_eq :
      Real.log (τ.im ^ 2 * ‖ModularForm.eta τ‖ ^ 6) =
        2 * Real.log τ.im + 6 * Real.log ‖ModularForm.eta τ‖ := by
    rw [Real.log_mul (pow_ne_zero 2 (ne_of_gt hτ)) (pow_ne_zero 6 (ne_of_gt heta_pos)),
      Real.log_pow, Real.log_pow]
    norm_num
  have h3_le_6 : 3 / (Real.pi * τ.im) ≤ 6 / (Real.pi * τ.im) := by
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h6_mul :
      6 * (-(Real.pi * τ.im / 12) + 1 / (2 * Real.pi * τ.im)) =
        -(Real.pi * τ.im / 2) + 3 / (Real.pi * τ.im) := by
    ring
  linarith
