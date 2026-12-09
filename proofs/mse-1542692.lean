import OMAStatements.S_mse_1542692

open OMA.S_mse_1542692 Filter Topology

private theorem areaPartial (n : ℕ) :
    ∑ i ∈ Finset.range n, area i = 1-1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, area, Nat.cast_succ]
    have h₁ : (n:ℝ)+1 ≠ 0 := by positivity
    have h₂ : (n:ℝ)+2 ≠ 0 := by positivity
    rw [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
    field_simp [h₁,h₂] <;> ring

theorem OMA.solution : type_of% @OMA.S_mse_1542692.main := by
  refine ⟨areaPartial, ?_⟩
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => by unfold area; positivity) 1).2
  simp_rw [areaPartial]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))