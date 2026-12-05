import OMAStatements.S_mo_229297
open OMA.S_mo_229297
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
namespace OMAAux_S_mo_229297

theorem main_aux :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (X : Fin n → Ω → ℝ) (δ t : ℝ),
      0 < n → 0 < δ → 0 < t →
      (∀ i, MemLp (X i) 2 μ) →
      Set.Pairwise Set.univ (fun i j => IndepFun (X i) (X j) μ) →
      μ {ω | t ≤ |(∑ i, X i ω) / (n : ℝ) ^ (1 + δ) -
          (∑ i, ∫ u, X i u ∂μ) / (n : ℝ) ^ (1 + δ)|} ≤
        ENNReal.ofReal ((∑ i, variance (X i) μ) / ((n : ℝ) ^ (1 + δ) * t) ^ 2)  := by
  intro Ω _ μ _ n X δ t hn hδ ht hX hind
  have hN : (0:ℝ) < (n : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hS : MemLp (∑ i, X i) 2 μ := memLp_finsetSum' _ (fun i _ => hX i)
  have h1 := meas_ge_le_variance_div_sq hS (mul_pos hN ht)
  have hv : variance (∑ i, X i) μ = ∑ i, variance (X i) μ :=
    IndepFun.variance_sum (fun i _ => hX i) (by rw [Finset.coe_univ]; exact hind)
  have hE : (∫ ω, (∑ i, X i) ω ∂μ) = ∑ i, ∫ u, X i u ∂μ := by
    simp only [Finset.sum_apply]
    exact integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))
  rw [hv, hE] at h1
  refine le_trans (le_of_eq (congrArg μ ?_)) h1
  ext ω
  simp only [Set.mem_setOf_eq, Finset.sum_apply]
  rw [div_sub_div_same, abs_div, abs_of_pos hN, le_div_iff₀ hN, mul_comm]
end OMAAux_S_mo_229297

theorem OMA.solution : type_of% @OMA.S_mo_229297.main := by exact @OMAAux_S_mo_229297.main_aux
