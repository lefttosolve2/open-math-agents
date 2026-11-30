import OMAStatements.S_mo_229297

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_229297.main := by
  intro Ω _ μ _ n X δ t hn _ ht hX hind
  let c := (n : ℝ) ^ (1 + δ)
  have hc : 0 < c := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  let S : Ω → ℝ := ∑ i, X i
  have hS : MemLp S 2 μ := by
    exact memLp_finsetSum' Finset.univ (fun i _ => hX i)
  have hint : ∫ ω, S ω ∂μ = ∑ i, ∫ ω, X i ω ∂μ := by
    simpa only [S, Finset.sum_apply] using
      (integral_finsetSum Finset.univ fun i _ => (hX i).integrable (by norm_num))
  have hvar : variance S μ = ∑ i, variance (X i) μ :=
    IndepFun.variance_sum (fun i _ => hX i) (by simpa using hind)
  have htail := meas_ge_le_variance_div_sq hS (mul_pos hc ht)
  rw [hint, hvar] at htail
  convert htail using 1
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, S, Finset.sum_apply]
  rw [← sub_div, abs_div, abs_of_pos hc, le_div_iff₀ hc, mul_comm t c]
