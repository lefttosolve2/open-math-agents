import OMAStatements.S_mo_337332

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_337332.main := by
  intro Ω _ μ _ n X a p c t _ _ ht hind hm hb hmean ha S G m g
  let Z : Fin n → Ω → ℝ := fun i ω ↦ (c * a i) * (X i ω - p)
  let v : ℝ≥0 := ⟨c^2 / 4, by positivity⟩
  have hZi : iIndepFun Z μ :=
    hind.comp (fun i x ↦ (c * a i) * (x - p)) (fun _ ↦ by fun_prop)
  have hb' (i : Fin n) : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hb i] with ω h
    rcases h with h | h <;> simp [h]
  have hZ (i : Fin n) : HasSubgaussianMGF (Z i) v μ := by
    have hi := hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (hb' i)
    rw [hmean i] at hi
    have hi' := hi.const_mul (c * a i)
    convert hi' using 1
    apply NNReal.eq
    change c^2 / 4 = (c * a i)^2 * ((↑((‖(1 : ℝ) - 0‖₊ / 2 : ℝ≥0)) : ℝ))^2
    simp only [sub_zero, nnnorm_one, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rcases ha i with h | h <;> rw [h] <;> ring
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hZi
    (s := (univ : Finset (Fin n))) (fun i _ ↦ hZ i)
  have hZsum (ω : Ω) : (∑ i, Z i ω) = S ω - m := by
    simp only [Z, mul_sub, sum_sub_distrib]
    rfl
  have hG : Integrable G μ := by
    have h := (hsum.integrable_exp_mul 1).const_mul (Real.exp m)
    convert h using 1
    funext ω
    change Real.exp (S ω) = Real.exp m * Real.exp (1 * ∑ i, Z i ω)
    rw [one_mul, hZsum, ← Real.exp_add]
    congr 1
    ring
  have hS : Integrable S μ := by
    apply integrable_finsetSum
    intro i _
    exact (Integrable.of_mem_Icc 0 1 (hm i).aemeasurable (hb' i)).const_mul _
  have hmeanS : (∫ ω, S ω ∂μ) = m := by
    change (∫ ω, ∑ i, (c * a i) * X i ω ∂μ) = _
    rw [integral_finsetSum]
    · simp [integral_const_mul, hmean, m]
    · intro i _
      exact (Integrable.of_mem_Icc 0 1 (hm i).aemeasurable (hb' i)).const_mul _
  have hj : Real.exp m ≤ g := by
    rw [← hmeanS]
    exact strictConvexOn_exp.convexOn.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (by simp) hS hG
  have hg : 0 < g + t := by linarith [Real.exp_pos m]
  let d := Real.log (g + t) - m
  have hd : 0 ≤ d := sub_nonneg.mpr ((Real.le_log_iff_exp_le hg).mpr (by linarith))
  have hIncl : {ω | t < G ω - g} ⊆ {ω | d ≤ ∑ i, Z i ω} := by
    intro ω hω
    have he : g + t < Real.exp (S ω) := by change t < Real.exp (S ω) - g at hω; linarith
    change d ≤ ∑ i, Z i ω
    rw [hZsum]
    exact sub_le_sub_right ((Real.log_lt_iff_lt_exp hg).mpr he).le m
  refine (measureReal_mono hIncl).trans ?_
  have hbnd := hsum.measure_ge_le hd
  have he : 2 * (↑(∑ _i : Fin n, v) : ℝ) = (n : ℝ) * c^2 / 2 := by
    rw [NNReal.coe_sum]
    change 2 * (∑ _i : Fin n, c^2 / 4) = _
    simp
    ring
  simpa only [he, d] using hbnd
