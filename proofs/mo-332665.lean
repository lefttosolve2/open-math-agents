import OMAStatements.S_mo_332665

open Filter MeasureTheory Set
open scoped ENat ENNReal Topology

private noncomputable def approxF (n : ℕ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.1 - 2 * Real.exp (-(((n : ℝ) * p.2) ^ 2)), -p.2;
     p.2, p.1 - 2 * Real.exp (-(((n : ℝ) * p.2) ^ 2))]

theorem OMA.solution : type_of% @OMA.S_mo_332665.main := by
  refine ⟨approxF, ?_, ?_, ?_⟩
  · intro n i j
    have h1 : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun p : ℝ × ℝ => p.1 - 2 * Real.exp (-(((n : ℝ) * p.2) ^ 2))) :=
      contDiff_fst.sub (contDiff_const.mul ((((contDiff_const.mul contDiff_snd).pow 2).neg).exp))
    fin_cases i <;> fin_cases j <;> simp only [approxF, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    · exact h1.contDiffOn
    · exact contDiff_snd.neg.contDiffOn
    · exact contDiff_snd.contDiffOn
    · exact h1.contDiffOn
  · intro n p hp
    simp only [approxF, Matrix.det_fin_two_of]
    by_cases hy : p.2 = 0
    · have hp1 : p.1 ^ 2 ≤ 1 := by
        have hdisk : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
        nlinarith [sq_nonneg p.2]
      have hexp : Real.exp (-(((n : ℝ) * p.2) ^ 2)) = 1 := by simp [hy]
      rw [hexp]
      nlinarith
    · have hy2 : 0 < p.2 ^ 2 := sq_pos_of_ne_zero hy
      have hsq : 0 ≤ (p.1 - 2 * Real.exp (-(((n : ℝ) * p.2) ^ 2))) ^ 2 := sq_nonneg _
      linarith
  · have h_eq : ∀ n (p : ℝ × ℝ),
        (∑ i : Fin 2, ∑ j : Fin 2,
          (approxF n p i j - OMA.S_mo_332665.matrixField p i j) ^ 2) =
        8 * (Real.exp (-(((n : ℝ) * p.2) ^ 2))) ^ 2 := by
      intro n p
      simp only [Fin.sum_univ_two, approxF, OMA.S_mo_332665.matrixField,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    simp_rw [h_eq]
    have h_meas : ∀ n : ℕ, Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (8 * (Real.exp (-(((n : ℝ) * p.2) ^ 2))) ^ 2)) := by
      intro n
      refine Measurable.ennreal_ofReal ?_
      fun_prop
    have h_bound : ∀ n : ℕ, ∀ᵐ p ∂(volume.restrict OMA.S_mo_332665.disk),
        ENNReal.ofReal (8 * (Real.exp (-(((n : ℝ) * p.2) ^ 2))) ^ 2) ≤ ENNReal.ofReal 8 := by
      intro n
      filter_upwards with p
      apply ENNReal.ofReal_le_ofReal
      have hexp_le : Real.exp (-(((n : ℝ) * p.2) ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith [sq_nonneg ((n : ℝ) * p.2)]
      have hexp_nonneg : 0 ≤ Real.exp (-(((n : ℝ) * p.2) ^ 2)) := (Real.exp_pos _).le
      nlinarith
    have h_disk_lt : volume OMA.S_mo_332665.disk < ⊤ := by
      have hsub : OMA.S_mo_332665.disk ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
        intro p hp
        have hdisk : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
        exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
      refine lt_of_le_of_lt (measure_mono hsub) ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp) (by simp)
    have h_bound_int : (∫⁻ _ : ℝ × ℝ, ENNReal.ofReal 8 ∂(volume.restrict OMA.S_mo_332665.disk)) ≠ ⊤ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ne_of_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_disk_lt)
    have h_zero_ae : ∀ᵐ p ∂(volume.restrict OMA.S_mo_332665.disk), p.2 ≠ 0 := by
      rw [ae_iff]
      have hsub : {p : ℝ × ℝ | ¬ p.2 ≠ 0} ⊆ (Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by
        intro p hp
        simp only [mem_ofPred_eq, not_not] at hp
        exact ⟨mem_univ _, hp⟩
      have hzero : volume ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
      exact le_antisymm ((measure_mono hsub).trans
        ((Measure.restrict_apply_le _ _).trans hzero.le)) zero_le
    have h_lim : ∀ᵐ p ∂(volume.restrict OMA.S_mo_332665.disk),
        Tendsto (fun n : ℕ => ENNReal.ofReal (8 * (Real.exp (-(((n : ℝ) * p.2) ^ 2))) ^ 2))
          atTop (𝓝 0) := by
      filter_upwards [h_zero_ae] with p hp2
      rw [← ENNReal.ofReal_zero]
      refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
      have hp2_sq : 0 < p.2 ^ 2 := sq_pos_of_ne_zero hp2
      have h_sq : Tendsto (fun n : ℕ => ((n : ℝ) * p.2) ^ 2) atTop atTop := by
        have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * p.2 ^ 2) atTop atTop :=
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
            hp2_sq
        simpa [mul_pow] using h1
      have h_exp : Tendsto (fun n : ℕ => Real.exp (-(((n : ℝ) * p.2) ^ 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h_sq)
      simpa using (tendsto_const_nhds.mul (h_exp.pow 2) :
        Tendsto (fun n : ℕ => 8 * (Real.exp (-(((n : ℝ) * p.2) ^ 2))) ^ 2) atTop (𝓝 (8 * 0 ^ 2)))
    have h_dom : Tendsto (fun (n : ℕ) => ∫⁻ p in OMA.S_mo_332665.disk,
        ENNReal.ofReal (8 * (Real.exp (-(((n : ℝ) * p.2) ^ 2))) ^ 2))
        atTop (𝓝 (∫⁻ _ in OMA.S_mo_332665.disk, (0 : ℝ≥0∞))) :=
      MeasureTheory.tendsto_lintegral_of_dominated_convergence
        (fun _ => ENNReal.ofReal 8) h_meas h_bound h_bound_int h_lim
    simpa using h_dom
