import OMAStatements.S_mo_229297

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_229297.main := by
  intro Ω _ μ _ n X δ t hn _ ht hX hP
  let c : ℝ := (n : ℝ)^(1+δ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hs : MemLp (∑ i, X i) 2 μ := by
    have e : (∑ i, X i) = fun ω => ∑ i, X i ω := funext fun _ => Finset.sum_apply _ _ _
    rw [e]
    exact memLp_finset_sum _ fun i _ => hX i
  have h := meas_ge_le_variance_div_sq hs (mul_pos hc ht)
  rw [IndepFun.variance_sum (fun i _ => hX i) (by simpa using hP)] at h
  simp only [Finset.sum_apply] at h
  rw [integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))] at h
  have he : {ω | t ≤ |(∑ i, X i ω) / c - (∑ i, ∫ u, X i u ∂μ) / c|} =
      {ω | c*t ≤ |(∑ i, X i ω) - (∑ i, ∫ u, X i u ∂μ)|} := by
    ext ω
    simp [Finset.sum_apply, ← sub_div, abs_div, abs_of_pos hc, le_div_iff₀ hc, mul_comm]
  rw [he]
  exact h
