import OMAStatements.S_mse_1542692

open OMA.S_mse_1542692


namespace OMA.S_mse_1542692

lemma area_eq (i : ℕ) :
    area i = 1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) := by
  unfold area
  field_simp
  ring

end OMA.S_mse_1542692

theorem OMA.solution : type_of% @OMA.S_mse_1542692.main := by
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, area i = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    calc
      ∑ i ∈ Finset.range n, area i
          = ∑ i ∈ Finset.range n,
              (1 / ((i : ℝ) + 1) - 1 / (((i : ℝ) + 1) + 1)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [area_eq]
            congr 1
            ring
      _ = 1 / (((0 : ℕ) : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
            simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
              (Finset.sum_range_sub' (fun i : ℕ => 1 / ((i : ℝ) + 1)) n)
      _ = 1 - 1 / ((n : ℝ) + 1) := by norm_num
  constructor
  · exact hsum
  · rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by
      unfold area
      positivity) (1 : ℝ)]
    have hfun : (fun n : ℕ => ∑ i ∈ Finset.range n, area i) =
        fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) := by
      funext n
      exact hsum n
    rw [hfun]
    have hlim : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact hlim
