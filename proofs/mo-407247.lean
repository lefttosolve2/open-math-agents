import OMAStatements.S_mo_407247

-- Problem: Are smooth functions with compact support a core for the Laplacian on compact manifolds with boundary?
-- Upstream: formal-conjectures statements/mo-407247.lean:0 (declaration OMA.S_mo_407247.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
Idea: integrate against the harmonic function 1. For v smooth with compact support
inside (0,1), the integral of v'' over (0,1) is v'(1) - v'(0) = 0, so the integral of
-v'' - 2 over (0,1) is -2 for every such v. On the unit interval the absolute value of the
integral is bounded by the L^1 norm, hence by the L^2 norm; so the L^2 distance from -v''
to the constant 2 = -u'' is at least 2, and it cannot tend to 0.
-/

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_407247.main := by
  rintro ⟨v, hv, -, h2⟩
  have hC1 : ∀ n, ContDiff ℝ 1 (deriv (v n)) := by
    intro n
    have h := (hv n).1
    exact (h.iterate_deriv 1).of_le (by exact_mod_cast le_top)
  have key : ∀ n, ∫ x in Set.Ioo (0:ℝ) 1, iteratedDeriv 2 (v n) x = 0 := by
    intro n
    obtain ⟨-, -, hsub⟩ := hv n
    have hz : ∀ x, x ∉ tsupport (v n) → deriv (v n) x = 0 := by
      intro x hx
      have : v n =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      rw [this.deriv_eq]; simp
    have h0 : deriv (v n) 0 = 0 := hz 0 (fun h => by simpa using (hsub h).1)
    have h1' : deriv (v n) 1 = 0 := hz 1 (fun h => by simpa using (hsub h).2)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_deriv_eq_sub]
    · simp [h0, h1']
    · intro x _; exact ((hC1 n).differentiable one_ne_zero) x
    · exact ((hC1 n).continuous_deriv le_rfl).intervalIntegrable _ _
  have hev : ∀ᶠ n in atTop, eLpNorm (fun x => - iteratedDeriv 2 (v n) x - 2) 2
      (volume.restrict (Set.Ioo (0:ℝ) 1)) < 2 :=
    h2 (Iio_mem_nhds (by norm_num))
  obtain ⟨n, hn⟩ := hev.exists
  set μ := volume.restrict (Set.Ioo (0:ℝ) 1) with hμdef
  set g : ℝ → ℝ := fun x => - iteratedDeriv 2 (v n) x - 2 with hgdef
  have hcont2 : Continuous (iteratedDeriv 2 (v n)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hC1 n).continuous_deriv le_rfl
  have hcont : Continuous g := (hcont2.neg).sub continuous_const
  have hint2 : Integrable (iteratedDeriv 2 (v n)) μ :=
    (hcont2.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioo_subset_Icc_self
  have hμ : μ Set.univ = 1 := by simp [μ]
  have hI : ∫ x, g x ∂μ = -2 := by
    simp only [g]
    rw [integral_sub (f := fun x => -iteratedDeriv 2 (v n) x) hint2.neg (integrable_const (2:ℝ)),
      integral_neg, key n]
    simp [μ]
  have hle : ‖∫ x, g x ∂μ‖ₑ ≤ eLpNorm g 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm]; exact enorm_integral_le_lintegral_enorm _
  have hle2 : eLpNorm g 1 μ ≤ eLpNorm g 2 μ := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
      hcont.aestronglyMeasurable (μ := μ)
    simpa [hμ] using this
  rw [hI] at hle
  have h2e : ‖(-2:ℝ)‖ₑ = 2 := by
    rw [enorm_neg, Real.enorm_eq_ofReal_abs]; norm_num
  have := hle.trans hle2
  rw [h2e] at this
  exact absurd hn (not_lt.mpr this)
