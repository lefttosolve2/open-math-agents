import OMAStatements.S_arxiv_2404_11550

open Filter
open scoped Asymptotics Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11550.main := by
  intro A α h ε hε
  let β := α + ε
  let b : ℕ → ℝ := fun m => ‖A m‖ / ((m : ℝ) + 1) ^ β
  have hb : Summable b := h β (lt_add_of_pos_right α hε)
  have hpos (m : ℕ) : 0 < ((m : ℝ) + 1) ^ β :=
    Real.rpow_pos_of_pos (by positivity) _
  have hb_nonneg (m : ℕ) : 0 ≤ b m := div_nonneg (norm_nonneg _) (hpos m).le
  constructor
  · exact Asymptotics.isLittleO_of_tendsto
      (fun m hm => ((hpos m).ne' hm).elim) hb.tendsto_atTop_zero
  · refine Asymptotics.isBigO_of_le' (c := ∑' m, b m) atTop fun N => ?_
    have hpow_nonneg : 0 ≤ ((N : ℝ) + 1) ^ max 0 β :=
      Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun m _ => norm_nonneg (A m)),
      Real.norm_of_nonneg hpow_nonneg]
    calc
      ∑ m ∈ Finset.range N, ‖A m‖ =
          ∑ m ∈ Finset.range N, b m * ((m : ℝ) + 1) ^ β := by
        exact Finset.sum_congr rfl fun m _ => (div_mul_cancel₀ _ (hpos m).ne').symm
      _ ≤ ∑ m ∈ Finset.range N, b m * ((N : ℝ) + 1) ^ max 0 β := by
        refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (hb_nonneg m)
        have hmN : (m : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (Finset.mem_range.mp hm).le
        calc
          ((m : ℝ) + 1) ^ β ≤ ((m : ℝ) + 1) ^ max 0 β :=
            Real.rpow_le_rpow_of_exponent_le
              (le_add_of_nonneg_left (Nat.cast_nonneg m)) (le_max_right 0 β)
          _ ≤ ((N : ℝ) + 1) ^ max 0 β :=
            Real.rpow_le_rpow (by positivity) (add_le_add_left hmN 1) (le_max_left 0 β)
      _ ≤ (∑' m, b m) * ((N : ℝ) + 1) ^ max 0 β := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (hb.sum_le_tsum _ fun m _ => hb_nonneg m) hpow_nonneg
