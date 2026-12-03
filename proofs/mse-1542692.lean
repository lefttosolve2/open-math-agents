import OMAStatements.S_mse_1542692

theorem OMA.solution : type_of% @OMA.S_mse_1542692.main := by
  have hs : ∀ n : ℕ, ∑ i ∈ Finset.range n, OMA.S_mse_1542692.area i = 1-1/((n:ℝ)+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, OMA.S_mse_1542692.area]
      push_cast
      field_simp
      ring
  refine ⟨hs, ?_⟩
  have hnn : ∀ i, 0 ≤ OMA.S_mse_1542692.area i := fun i => by
    unfold OMA.S_mse_1542692.area; positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  simp_rw [hs]
  have : Filter.Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub this
