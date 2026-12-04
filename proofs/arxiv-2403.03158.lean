import OMAStatements.S_arxiv_2403_03158

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03158.main := by
  intro α hα0 hα2
  let f : ℝ → ℝ := fun r =>
    (3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
      (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2
  have hf_cont : ContinuousOn f (Set.Icc (1 : ℝ) 2) := by
    intro r hr
    have hr0 : r ≠ 0 := by linarith [hr.1]
    have h1 := Real.continuousAt_rpow_const r (α - 1) (Or.inl hr0)
    have h2 := Real.continuousAt_rpow_const r (α - 2) (Or.inl hr0)
    have h3 := Real.continuousAt_rpow_const r α (Or.inl hr0)
    have h4 := Real.continuousAt_rpow_const r (α - 3) (Or.inl hr0)
    have h5 : ContinuousAt (fun x : ℝ => (2 - x) ^ 2) r :=
      (continuousAt_const.sub continuousAt_id).pow 2
    exact (((((continuousAt_const.mul (continuousAt_const.mul h1)).mul
      (continuousAt_const.mul h2)).sub
      ((continuousAt_const.sub h3).mul (continuousAt_const.mul h4))).mul h5)).continuousWithinAt
  rcases le_or_gt 1 α with hα1 | hα1
  · have hnonneg : ∀ r ∈ Set.Icc (1 : ℝ) 2, 0 ≤ f r := by
      intro r hr
      have hr_pos : 0 < r := by linarith [hr.1]
      have hfactor : f r = α * (α - 1) * r ^ (α - 3) *
          ((4 * α - 2) * r ^ α + (2 - α)) * (2 - r) ^ 2 := by
        have hpow1 : r ^ (α - 1) * r ^ (α - 2) = r ^ (α - 3) * r ^ α := by
          rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
          congr 1; ring
        dsimp only [f]
        calc (3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
              (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2
            = (3 * α ^ 2 * (α - 1) * (r ^ (α - 1) * r ^ (α - 2)) -
              (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2 := by ring
          _ = (3 * α ^ 2 * (α - 1) * (r ^ (α - 3) * r ^ α) -
              (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2 := by rw [hpow1]
          _ = α * (α - 1) * r ^ (α - 3) * ((4 * α - 2) * r ^ α + (2 - α)) * (2 - r) ^ 2 := by ring
      rw [hfactor]
      have h1 : 0 ≤ α * (α - 1) := mul_nonneg hα0.le (by linarith)
      have h2 : 0 ≤ r ^ (α - 3) := Real.rpow_nonneg hr_pos.le _
      have h3 : 0 ≤ (4 * α - 2) * r ^ α + (2 - α) := by
        have : 0 ≤ (4 * α - 2) * r ^ α := mul_nonneg (by linarith) (Real.rpow_nonneg hr_pos.le _)
        linarith
      have h4 : 0 ≤ (2 - r) ^ 2 := sq_nonneg _
      exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4
    have hint_nn : 0 ≤ ∫ r in (1 : ℝ)..2, f r :=
      intervalIntegral.integral_nonneg (by norm_num) hnonneg
    have hsq : 0 < α ^ 2 := sq_pos_of_pos hα0
    linarith
  · -- Case 0 < α < 1: exact integration by parts via G(r) = (r^α - 1)*α*(α-1)*r^(α-2) + α^2*r^(2α-2)
    let G : ℝ → ℝ := fun r =>
      (r ^ α - 1) * (α * (α - 1) * r ^ (α - 2)) + α ^ 2 * r ^ (2 * α - 2)
    have hG_deriv : ∀ r ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt (fun x => G x * (2 - x) ^ 2) (f r - 2 * G r * (2 - r)) r := by
      intro r hr
      have hr1 : 1 ≤ r := by simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hr.1
      have hr_pos : 0 < r := by linarith
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hd1 : HasDerivAt (fun x : ℝ => x ^ α - 1) (α * r ^ (α - 1)) r :=
        (Real.hasDerivAt_rpow_const (Or.inl hr_ne)).sub_const 1
      have hd2 : HasDerivAt (fun x : ℝ => α * (α - 1) * x ^ (α - 2))
          (α * (α - 1) * ((α - 2) * r ^ (α - 2 - 1))) r :=
        (Real.hasDerivAt_rpow_const (Or.inl hr_ne)).const_mul _
      have hd3 : HasDerivAt (fun x : ℝ => α ^ 2 * x ^ (2 * α - 2))
          (α ^ 2 * ((2 * α - 2) * r ^ (2 * α - 2 - 1))) r :=
        (Real.hasDerivAt_rpow_const (Or.inl hr_ne)).const_mul _
      have hdG_raw := (hd1.mul hd2).add hd3
      have hdG_eq : α * r ^ (α - 1) * (α * (α - 1) * r ^ (α - 2)) +
          (r ^ α - 1) * (α * (α - 1) * ((α - 2) * r ^ (α - 2 - 1))) +
          α ^ 2 * ((2 * α - 2) * r ^ (2 * α - 2 - 1)) =
          3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
            (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3)) := by
        have hp1 : r ^ (2 * α - 2 - 1) = r ^ (α - 1) * r ^ (α - 2) := by
          rw [← Real.rpow_add hr_pos]; congr 1; ring
        have hp2 : r ^ (α - 2 - 1) = r ^ (α - 3) := by congr 1; ring
        rw [hp1, hp2]
        ring
      have hdG : HasDerivAt G
          (3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
            (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) r := by
        rwa [hdG_eq] at hdG_raw
      have hdsq : HasDerivAt (fun x : ℝ => (2 - x) ^ 2) (-2 * (2 - r)) r := by
        have hsub : HasDerivAt (fun x : ℝ => 2 - x) (-1) r := (hasDerivAt_id r).const_sub 2
        have h := hsub.pow 2
        have hv : ((2 : ℕ) : ℝ) * (2 - r) ^ (2 - 1) * (-1) = -2 * (2 - r) := by norm_num
        rwa [hv] at h
      have hprod := hdG.mul hdsq
      have hpeq : (3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
          (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2 +
          G r * (-2 * (2 - r)) = f r - 2 * G r * (2 - r) := by
        dsimp only [f]; ring
      rwa [hpeq] at hprod
    have hG_cont : ContinuousOn (fun r => 2 * G r * (2 - r)) (Set.Icc (1 : ℝ) 2) := by
      intro r hr
      have hr0 : r ≠ 0 := by linarith [hr.1]
      have h1 := Real.continuousAt_rpow_const r α (Or.inl hr0)
      have h2 := Real.continuousAt_rpow_const r (α - 2) (Or.inl hr0)
      have h3 := Real.continuousAt_rpow_const r (2 * α - 2) (Or.inl hr0)
      have hG : ContinuousAt G r :=
        ((h1.sub continuousAt_const).mul (continuousAt_const.mul h2)).add
          (continuousAt_const.mul h3)
      exact ((continuousAt_const.mul hG).mul (continuousAt_const.sub continuousAt_id)).continuousWithinAt
    have hftc : ∫ r in (1 : ℝ)..2, (f r - 2 * G r * (2 - r)) =
        G 2 * (2 - 2) ^ 2 - G 1 * (2 - 1) ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
        ((hf_cont.sub hG_cont).intervalIntegrable_of_Icc (by norm_num))
    have hftc_lhs : ∫ r in (1 : ℝ)..2, (f r - 2 * G r * (2 - r)) =
        (∫ r in (1 : ℝ)..2, f r) - ∫ r in (1 : ℝ)..2, 2 * G r * (2 - r) :=
      intervalIntegral.integral_sub (hf_cont.intervalIntegrable_of_Icc (by norm_num))
        (hG_cont.intervalIntegrable_of_Icc (by norm_num))
    have hG1 : G 1 = α ^ 2 := by simp [G]
    have hrel : α ^ 2 + ∫ r in (1 : ℝ)..2, f r = ∫ r in (1 : ℝ)..2, 2 * G r * (2 - r) := by
      rw [hftc_lhs, hG1] at hftc
      linarith
    rw [hrel]
    have hG_pos : ∀ r ∈ Set.Icc (1 : ℝ) 2, 0 < G r := by
      intro r hr
      have hr_pos : 0 < r := by linarith [hr.1]
      have hG_fac : G r = α * r ^ (α - 2) * ((2 * α - 1) * r ^ α + (1 - α)) := by
        have hp : r ^ (2 * α - 2) = r ^ (α - 2) * r ^ α := by
          rw [← Real.rpow_add hr_pos]; congr 1; ring
        dsimp only [G]
        rw [hp]
        ring
      rw [hG_fac]
      refine mul_pos (mul_pos hα0 (Real.rpow_pos_of_pos hr_pos _)) ?_
      rcases le_or_gt (1 / 2 : ℝ) α with hhalf | hhalf
      · have h1 : 0 ≤ (2 * α - 1) * r ^ α := mul_nonneg (by linarith) (Real.rpow_nonneg hr_pos.le _)
        linarith
      · have hlog2_lt1 : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
          linarith [Real.exp_one_gt_d9]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h1_sub_pos : 0 < 1 - α * Real.log 2 := by nlinarith
        have hexp_inv : 1 - α * Real.log 2 ≤ (2 ^ α)⁻¹ := by
          have h1 := Real.add_one_le_exp (-(α * Real.log 2))
          have h2 : Real.exp (-(α * Real.log 2)) = (2 ^ α)⁻¹ := by
            rw [Real.exp_neg, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
          linarith
        have hr_le : r ^ α ≤ (1 - α * Real.log 2)⁻¹ := by
          calc r ^ α ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow hr_pos.le hr.2 hα0.le
            _ ≤ (1 - α * Real.log 2)⁻¹ := by
                rw [le_inv_comm₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α) h1_sub_pos]
                exact hexp_inv
        have hprod_lt : (1 - 2 * α) * r ^ α < 1 - α := by
          have hstep : (1 - 2 * α) * r ^ α ≤ (1 - 2 * α) * (1 - α * Real.log 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hr_le (by linarith)
          have hstrict : (1 - 2 * α) * (1 - α * Real.log 2)⁻¹ < 1 - α := by
            rw [← div_eq_mul_inv, div_lt_iff₀ h1_sub_pos]
            nlinarith
          exact lt_of_le_of_lt hstep hstrict
        linarith
    have hnonneg : ∀ r ∈ Set.Icc (1 : ℝ) 2, 0 ≤ 2 * G r * (2 - r) := fun r hr =>
      mul_nonneg (mul_nonneg (by norm_num) (hG_pos r hr).le) (by linarith [hr.2])
    have hstrict_at : 0 < 2 * G (3 / 2) * (2 - 3 / 2) := by
      have hG32 := hG_pos (3 / 2) ⟨by norm_num, by norm_num⟩
      linarith
    exact intervalIntegral.integral_pos (by norm_num) hG_cont (fun r hr => hnonneg r ⟨hr.1.le, hr.2⟩)
      ⟨3 / 2, ⟨by norm_num, by norm_num⟩, hstrict_at⟩
