import OMAStatements.S_arxiv_2404_11550

open Filter Asymptotics
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11550.main := by
  intro A α hA ε hε
  set β := α + ε with hβ
  have hs := hA β (by linarith)
  have hpos : ∀ m : ℕ, 0 < ((m : ℝ) + 1) ^ β := fun m => Real.rpow_pos_of_pos (by positivity) _
  constructor
  · rw [isLittleO_iff_tendsto (fun x hx => absurd hx (hpos x).ne')]
    exact hs.tendsto_atTop_zero
  · apply IsBigO.of_bound (∑' m, ‖A m‖ / ((m : ℝ) + 1) ^ β)
    filter_upwards with N
    have hT : 0 ≤ ∑' m, ‖A m‖ / ((m : ℝ) + 1) ^ β :=
      tsum_nonneg (fun m => div_nonneg (norm_nonneg _) (hpos m).le)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc ∑ m ∈ Finset.range N, ‖A m‖
        ≤ ∑ m ∈ Finset.range N, (‖A m‖ / ((m : ℝ) + 1) ^ β) * ((N : ℝ) + 1) ^ max 0 β := by
          apply Finset.sum_le_sum
          intro m hm
          have hmN : (m : ℝ) + 1 ≤ (N : ℝ) + 1 := by
            have := Finset.mem_range.mp hm
            have : (m : ℝ) < N := by exact_mod_cast this
            linarith
          have hle : ((m : ℝ) + 1) ^ β ≤ ((N : ℝ) + 1) ^ max 0 β := by
            calc ((m : ℝ) + 1) ^ β ≤ ((m : ℝ) + 1) ^ max 0 β :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]) (le_max_right _ _)
              _ ≤ ((N : ℝ) + 1) ^ max 0 β :=
                  Real.rpow_le_rpow (by positivity) hmN (le_max_left _ _)
          rw [div_mul_eq_mul_div, le_div_iff₀ (hpos m)]
          exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = (∑ m ∈ Finset.range N, ‖A m‖ / ((m : ℝ) + 1) ^ β) * ((N : ℝ) + 1) ^ max 0 β := by
          rw [Finset.sum_mul]
      _ ≤ (∑' m, ‖A m‖ / ((m : ℝ) + 1) ^ β) * ((N : ℝ) + 1) ^ max 0 β := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
          exact hs.sum_le_tsum _ (fun m _ => div_nonneg (norm_nonneg _) (hpos m).le)
