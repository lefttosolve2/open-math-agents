import OMAStatements.S_arxiv_2603_29048

open OMA.S_arxiv_2603_29048
open Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_29048.main := by
  intro y C b ε hy hC hb hε hstep h0
  have hb0 : 0 < b := by linarith
  have he : ε ≠ 0 := ne_of_gt hε
  let A : ℝ := -1 / ε
  let B (n : ℕ) : ℝ := -1 / ε ^ 2 + -(n : ℝ) / ε
  have hA : 1 + A * (1 + ε) = A := by
    dsimp [A]
    field_simp
    <;> ring
  have hB (n : ℕ) : (n : ℝ) + B n * (1 + ε) = B (n + 1) := by
    dsimp [B]
    push_cast
    field_simp
    <;> ring
  have hd (n : ℕ) : y n ≤ C ^ A * b ^ B n := by
    induction n with
    | zero =>
      simpa [A, B] using h0
    | succ n ih =>
      calc
        y (n + 1) ≤ C * b ^ n * y n ^ (1 + ε) := hstep n
        _ ≤ C * b ^ n * (C ^ A * b ^ B n) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hy n) ih (by linarith)) (by positivity)
        _ = (C ^ (1 : ℝ) * C ^ (A * (1 + ε))) *
            (b ^ (n : ℝ) * b ^ (B n * (1 + ε))) := by
          rw [Real.mul_rpow (by positivity : 0 ≤ C ^ A) (by positivity : 0 ≤ b ^ B n),
              ← Real.rpow_mul hC.le, ← Real.rpow_mul hb0.le,
              Real.rpow_one, Real.rpow_natCast]
          ring
        _ = C ^ A * b ^ B (n + 1) := by
          rw [← Real.rpow_add hC, ← Real.rpow_add hb0, hA, hB]
  have hbound (n : ℕ) : y n ≤ C ^ (-1 / ε) * b ^ (-1 / ε ^ 2) * b ^ (-(n : ℝ) / ε) := by
    simpa only [A, B, Real.rpow_add hb0, mul_assoc] using hd n
  refine ⟨hbound, ?_⟩
  have hq : b ^ A < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by dsimp [A]; exact div_neg_of_neg_of_pos (by norm_num) hε)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hb0.le A) hq
  have ht' : Tendsto (fun n : ℕ => (C ^ A * b ^ (-1 / ε ^ 2)) * (b ^ A) ^ n)
      atTop (nhds 0) := by
    simpa only [mul_zero] using ht.const_mul (C ^ A * b ^ (-1 / ε ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' hy ?_
  intro n
  have hpow : (b ^ A) ^ n = b ^ (-(n : ℝ) / ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    congr 1
    dsimp [A]
    ring
  change y n ≤ C ^ A * b ^ (-1 / ε ^ 2) * (b ^ A) ^ n
  rw [hpow]
  exact hbound n
