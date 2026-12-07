import OMAStatements.S_mse_620673
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_620673.main := by
  have hb : ∀ n : ℕ, (∏ i ∈ Finset.range n, (2 * (i : ℝ) + 1)) / (2 * (n : ℝ)) ^ n ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    rcases n with _ | m
    · simp
    · have hm := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      have hP : ∏ i ∈ Finset.range (m + 1), (2 * (i : ℝ) + 1) ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ m := by
        rw [Finset.prod_range_succ']
        calc (∏ i ∈ Finset.range m, (2 * ((i + 1 : ℕ) : ℝ) + 1)) * (2 * ((0 : ℕ) : ℝ) + 1)
            = ∏ i ∈ Finset.range m, (2 * ((i + 1 : ℕ) : ℝ) + 1) := by simp
          _ ≤ ∏ i ∈ Finset.range m, (2 * ((m + 1 : ℕ) : ℝ)) := by
            apply Finset.prod_le_prod
            · intro i _
              positivity
            · intro i hi
              have hi' : i < m := Finset.mem_range.mp hi
              have hle : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ m)
              push_cast
              linarith
          _ = (2 * ((m + 1 : ℕ) : ℝ)) ^ m := by rw [Finset.prod_const, Finset.card_range]
      have hpos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ (pow_pos hpos _) (by positivity), pow_succ]
      calc (∏ i ∈ Finset.range (m + 1), (2 * (i : ℝ) + 1)) * (((m + 1 : ℕ) : ℝ) + 1)
          ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ m * (2 * ((m + 1 : ℕ) : ℝ)) := by
            refine mul_le_mul hP ?_ (by positivity) (by positivity)
            push_cast
            linarith
        _ = 1 * ((2 * ((m + 1 : ℕ) : ℝ)) ^ m * (2 * ((m + 1 : ℕ) : ℝ))) := by ring
  exact squeeze_zero (fun n => by positivity) hb tendsto_one_div_add_atTop_nhds_zero_nat
