import OMAStatements.S_mo_229297

open MeasureTheory ProbabilityTheory
namespace D7Chebyshev

theorem whole : type_of% @OMA.S_mo_229297.main := by
  intro Ω _ μ _ n X δ t hn _ ht hX hind
  let P : ℝ := (n : ℝ) ^ (1 + δ)
  let total : Ω → ℝ := fun ω => ∑ i, X i ω
  have hp : 0 < P := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hsum : MemLp total 2 μ := by
    simpa only [total] using memLp_finsetSum Finset.univ (fun i _ => hX i)
  have hmean : (∫ ω, total ω ∂μ) = ∑ i, ∫ ω, X i ω ∂μ := by
    exact integral_finsetSum Finset.univ (fun i _ => MemLp.integrable (by norm_num) (hX i))
  have hv : variance total μ = ∑ i, variance (X i) μ := by
    have h := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hX i)
      (by simpa using hind)
    calc
      variance total μ = variance (∑ i, X i) μ := by
        apply variance_congr
        exact Filter.Eventually.of_forall (fun ω => by simp [total])
      _ = _ := h
  have h := meas_ge_le_variance_div_sq hsum (mul_pos hp ht)
  have hevent : {ω | t ≤ |total ω / P - (∑ i, ∫ u, X i u ∂μ) / P|} =
      {ω | P * t ≤ |total ω - ∫ u, total u ∂μ|} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [hmean, ← sub_div, abs_div, abs_of_pos hp, le_div_iff₀ hp, mul_comm t P]
  change μ {ω | t ≤ |total ω / P - (∑ i, ∫ u, X i u ∂μ) / P|} ≤
    ENNReal.ofReal ((∑ i, variance (X i) μ) / (P * t) ^ 2)
  rw [hevent]
  simpa only [hv] using h

end D7Chebyshev

theorem OMA.solution : type_of% @OMA.S_mo_229297.main := D7Chebyshev.whole
