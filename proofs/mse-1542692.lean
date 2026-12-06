import OMAStatements.S_mse_1542692

open OMA.S_mse_1542692
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mse_1542692.main := by
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, area i = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [area]
      push_cast
      field_simp
      ring
  refine ⟨hsum, ?_⟩
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun i => by dsimp [area]; positivity) 1).2 ?_
  have hfun : (fun n : ℕ => ∑ i ∈ Finset.range n, area i) =
      fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) := funext hsum
  rw [hfun]
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [one_div] using hinv
  simpa using tendsto_const_nhds.sub ht
