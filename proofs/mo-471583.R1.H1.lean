import OMAReductions.R_mo_471583_R1

-- Credit: @bigdegenenergy
open OMA.S_mo_471583 (radical)

theorem OMA.solution : OMA.R_mo_471583_R1.H1 := by
  intro α ε hα _ hprod
  obtain ⟨K, hK, hbound⟩ := hprod
  have hα₂ : 0 < α ^ (2 : ℕ) := pow_pos hα 2
  let q : ℝ := K / α ^ (2 : ℕ)
  have hq : 0 < q := div_pos hK hα₂
  let C : ℝ := q ^ (1 / 3 : ℝ)
  have hC : 0 < C := Real.rpow_pos_of_pos hq _
  have hC₃ : C ^ (3 : ℕ) = q := by
    calc
      C ^ (3 : ℕ) = q ^ ((1 / 3 : ℝ) * (3 : ℕ)) :=
        (Real.rpow_mul_natCast hq.le _ _).symm
      _ = q := by norm_num
  refine ⟨C, hC, ?_⟩
  intro a b c habc ha hb
  let r : ℝ := radical (a * b * c)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hc : 0 ≤ (c : ℝ) := Nat.cast_nonneg _
  have hlower : α ^ (2 : ℕ) * (c : ℝ) ^ (3 : ℕ) ≤ ((a * b * c : ℕ) : ℝ) := by
    simp only [Nat.cast_mul]
    calc
      α ^ (2 : ℕ) * (c : ℝ) ^ (3 : ℕ) = (α * c) * (α * c) * c := by ring
      _ ≤ (a : ℝ) * (b : ℝ) * c :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul ha hb (mul_nonneg hα.le hc) (Nat.cast_nonneg _)) hc
  have hpower : r ^ (3 * (1 + ε)) = (r ^ (1 + ε)) ^ (3 : ℕ) := by
    rw [mul_comm (3 : ℝ) (1 + ε)]
    simpa using Real.rpow_mul_natCast hr (1 + ε) 3
  change (c : ℝ) < C * r ^ (1 + ε)
  apply lt_of_pow_lt_pow_left₀ 3 (mul_nonneg hC.le (Real.rpow_nonneg hr _))
  apply (mul_lt_mul_iff_right₀ hα₂).mp
  calc
    α ^ (2 : ℕ) * (c : ℝ) ^ (3 : ℕ) < K * r ^ (3 * (1 + ε)) :=
      hlower.trans_lt (hbound a b c habc ha hb)
    _ = α ^ (2 : ℕ) * (C * r ^ (1 + ε)) ^ (3 : ℕ) := by
      rw [hpower, mul_pow, hC₃, ← mul_assoc]
      congr 1
      exact (mul_div_cancel₀ K hα₂.ne').symm
