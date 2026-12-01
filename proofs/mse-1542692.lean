import OMAStatements.S_mse_1542692

-- Credit: @Oceanswave
/-! Direct proof of `mse-1542692`: telescopes `1/((i+1)(i+2)) = 1/(i+1) - 1/(i+2)` by
induction and concludes `HasSum area 1` via `hasSum_iff_tendsto_nat_of_nonneg`. -/

open OMA.S_mse_1542692

theorem OMA.solution : type_of% @OMA.S_mse_1542692.main := by
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, area i = 1 - 1 / ((n : ℝ) + 1) := fun n => by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [area]
      push_cast
      field_simp
      ring
  refine ⟨hsum, (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by dsimp only [area]; positivity) 1).mpr ?_⟩
  simp_rw [hsum]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
