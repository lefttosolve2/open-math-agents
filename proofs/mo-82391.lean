import OMAStatements.S_mo_82391

open MeasureTheory Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82391.main) := by
  intro hmain
  have hdiff : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℝ => (1 : ℝ)) (Set.Ioi 0) :=
    contDiffOn_const
  have hcm : ∀ n : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (fun _ : ℝ => (1 : ℝ)) x := by
    intro n x _
    cases n with
    | zero => simp
    | succ k =>
      rw [iteratedDeriv_succ']
      have h0 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ : ℝ => (0 : ℝ) := by
        funext y; exact deriv_const y (1 : ℝ)
      rw [h0, show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl, iteratedDeriv_const_zero]
      simp
  obtain ⟨g, hg_int, hrep⟩ := hmain (fun _ => (1 : ℝ)) hdiff hcm
  have hlim : Tendsto (fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(((n + 1 : ℕ) : ℝ) * t)) * g t)
      atTop (𝓝 (∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖g t‖) ?_ hg_int.norm ?_ ?_
    · intro n
      have hc : Continuous (fun t : ℝ => Real.exp (-(((n + 1 : ℕ) : ℝ) * t))) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
      exact hc.aestronglyMeasurable.mul hg_int.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
      have hexp : Real.exp (-(((n + 1 : ℕ) : ℝ) * t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have ht' : 0 ≤ t := le_of_lt ht
        nlinarith
      calc
        Real.exp (-(((n + 1 : ℕ) : ℝ) * t)) * ‖g t‖ ≤ 1 * ‖g t‖ :=
          mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
        _ = ‖g t‖ := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hneg : Tendsto (fun n : ℕ => -(((n + 1 : ℕ) : ℝ) * t)) atTop atBot := by
        have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        have h2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * t) atTop atTop :=
          h1.atTop_mul_const ht
        exact tendsto_neg_atTop_atBot.comp h2
      have h0 : Tendsto (fun n : ℕ => Real.exp (-(((n + 1 : ℕ) : ℝ) * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hneg
      simpa using h0.mul_const (g t)
  simp only [integral_zero] at hlim
  have hconst : Tendsto (fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(((n + 1 : ℕ) : ℝ) * t)) * g t)
      atTop (𝓝 (1 : ℝ)) := by
    have heq : (fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(((n + 1 : ℕ) : ℝ) * t)) * g t) =
        fun _ => (1 : ℝ) := by
      funext n
      exact (hrep ((n + 1 : ℕ) : ℝ) (by positivity)).symm
    rw [heq]
    exact tendsto_const_nhds
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hconst hlim
  norm_num at h10
