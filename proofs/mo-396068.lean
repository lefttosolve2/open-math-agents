import OMAStatements.S_mo_396068

theorem OMA.solution : type_of% @OMA.S_mo_396068.main := by
  intro a X C hX ha hC j
  have hterm (i : ℕ) : |a i j * X i| ≤ |a i j| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hX i)
  have hs := (ha j).of_nonneg_of_le (fun i => abs_nonneg (a i j * X i)) hterm
  have hn : Summable (fun i => ‖a i j * X i‖) := by simpa [Real.norm_eq_abs] using hs
  calc
    _ ≤ ∑' i, |a i j * X i| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ ∑' i, |a i j| := hs.tsum_le_tsum hterm (ha j)
    _ ≤ C := hC j
