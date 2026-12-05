import OMAStatements.S_mo_229297
import Mathlib

/-!
This is the Chebyshev inequality applied to the sum of the variables at the threshold
`t * n ^ (1 + δ)`, together with the additivity of the variance for pairwise independent
square-integrable variables and the linearity of the integral.
-/

theorem OMA.solution : type_of% @OMA.S_mo_229297.main := by
  intro Ω _ μ _ n X δ t hn _ ht hX hindep
  have hN : 0 < (n : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hS : MeasureTheory.MemLp (∑ i, X i) 2 μ :=
    MeasureTheory.memLp_finsetSum' _ fun i _ => hX i
  have hint : ∀ i, MeasureTheory.Integrable (X i) μ := fun i => (hX i).integrable one_le_two
  have hE : ∫ ω, (∑ i, X i) ω ∂μ = ∑ i, ∫ u, X i u ∂μ := by
    simp only [Finset.sum_apply]
    exact MeasureTheory.integral_finsetSum _ fun i _ => hint i
  have hvar : ProbabilityTheory.variance (∑ i, X i) μ =
      ∑ i, ProbabilityTheory.variance (X i) μ :=
    ProbabilityTheory.IndepFun.variance_sum (fun i _ => hX i)
      (fun i _ j _ hij => hindep (Set.mem_univ i) (Set.mem_univ j) hij)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hS (mul_pos ht hN)
  have hset : {ω | t ≤ |(∑ i, X i ω) / (n : ℝ) ^ (1 + δ) -
        (∑ i, ∫ u, X i u ∂μ) / (n : ℝ) ^ (1 + δ)|} =
      {ω | t * (n : ℝ) ^ (1 + δ) ≤ |(∑ i, X i) ω - ∫ ω, (∑ i, X i) ω ∂μ|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hE, Finset.sum_apply, ← sub_div, abs_div, abs_of_pos hN, le_div_iff₀ hN]
  have hμ : μ {ω | t ≤ |(∑ i, X i ω) / (n : ℝ) ^ (1 + δ) -
        (∑ i, ∫ u, X i u ∂μ) / (n : ℝ) ^ (1 + δ)|} =
      μ {ω | t * (n : ℝ) ^ (1 + δ) ≤ |(∑ i, X i) ω - ∫ ω, (∑ i, X i) ω ∂μ|} := by
    rw [hset]
  have hfinal : μ {ω | t * (n : ℝ) ^ (1 + δ) ≤ |(∑ i, X i) ω - ∫ ω, (∑ i, X i) ω ∂μ|} ≤
      ENNReal.ofReal ((∑ i, ProbabilityTheory.variance (X i) μ) /
        ((n : ℝ) ^ (1 + δ) * t) ^ 2) := by
    rw [← hvar, mul_comm ((n : ℝ) ^ (1 + δ)) t]
    exact hcheb
  exact hμ.le.trans hfinal
