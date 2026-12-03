import OMAStatements.S_mo_229297

namespace OMA.P_mo_229297
open OMA.S_mo_229297 MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

theorem solution :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (X : Fin n → Ω → ℝ) (δ t : ℝ),
      0 < n → 0 < δ → 0 < t →
      (∀ i, MemLp (X i) 2 μ) →
      Set.Pairwise Set.univ (fun i j => IndepFun (X i) (X j) μ) →
      μ {ω | t ≤ |(∑ i, X i ω) / (n : ℝ) ^ (1 + δ) -
          (∑ i, ∫ u, X i u ∂μ) / (n : ℝ) ^ (1 + δ)|} ≤
        ENNReal.ofReal ((∑ i, variance (X i) μ) / ((n : ℝ) ^ (1 + δ) * t) ^ 2) := by
  intro Ω _ μ _ n X δ t hn _ ht hmem hindep
  set c : ℝ := (n : ℝ) ^ (1 + δ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  set S : Ω → ℝ := fun ω => ∑ i : Fin n, X i ω
  have hS_mem : MemLp S 2 μ := memLp_finset_sum Finset.univ fun i _ => hmem i
  have hS_int : ∫ u, S u ∂μ = ∑ i : Fin n, ∫ u, X i u ∂μ :=
    MeasureTheory.integral_finsetSum Finset.univ fun i _ => (hmem i).integrable one_le_two
  have hset : {ω | t ≤ |(∑ i, X i ω) / c - (∑ i, ∫ u, X i u ∂μ) / c|} =
      {ω | c * t ≤ |S ω - ∫ u, S u ∂μ|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hS_int, S]
    rw [← sub_div, abs_div, abs_of_pos hc_pos, le_div_iff₀ hc_pos, mul_comm t c]
  rw [hset]
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hS_mem (mul_pos hc_pos ht)
  have hvar : variance S μ = ∑ i : Fin n, variance (X i) μ := by
    rw [variance_fun_sum (fun i => hmem i)]
    have hcov : ∀ i : Fin n, ∀ j : Fin n, i ≠ j → covariance (X i) (X j) μ = 0 := by
      intro i j hij
      exact (hindep (Set.mem_univ i) (Set.mem_univ j) hij).covariance_eq_zero (hmem i) (hmem j)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · exact covariance_self (hmem i).aemeasurable
    · intro j _ hji
      exact hcov i j (Ne.symm hji)
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [← hvar]
  exact hcheb

end OMA.P_mo_229297

theorem OMA.solution : type_of% @OMA.S_mo_229297.main := OMA.P_mo_229297.solution
