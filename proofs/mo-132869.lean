import OMAStatements.S_mo_132869

namespace OMA.P_mo_132869

open OMA.S_mo_132869

theorem solution : (¬ Summable (fun n : ℕ => 1 / Real.sqrt (1 + (Real.pi*(n : ℝ))^2))) ∧
    Summable (fun n : ℕ => 1 / (1 + (Real.pi*(n : ℝ))^2)) := by
  refine ⟨?_, ?_⟩
  · intro hsum
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hle : ∀ n : ℕ, (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1)) ≤
        1 / Real.sqrt (1 + (Real.pi * (n : ℝ)) ^ 2) := by
      intro n
      have hpos : 0 < Real.sqrt (1 + (Real.pi * (n : ℝ)) ^ 2) := by positivity
      have hsq : 1 + (Real.pi * (n : ℝ)) ^ 2 ≤ (4 * ((n : ℝ) + 1)) ^ 2 := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hpi0 : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
        have hpin : Real.pi * (n : ℝ) ≤ 4 * (n : ℝ) := mul_le_mul_of_nonneg_right hpi.le hn
        have hsq' : (Real.pi * (n : ℝ)) ^ 2 ≤ (4 * (n : ℝ)) ^ 2 := by nlinarith [mul_nonneg hpi0 hn]
        nlinarith
      have hsqrt : Real.sqrt (1 + (Real.pi * (n : ℝ)) ^ 2) ≤ 4 * ((n : ℝ) + 1) := by
        calc Real.sqrt (1 + (Real.pi * (n : ℝ)) ^ 2)
            ≤ Real.sqrt ((4 * ((n : ℝ) + 1)) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 4 * ((n : ℝ) + 1) := Real.sqrt_sq (by positivity)
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le hpos hsqrt
    have hharm : Summable (fun n : ℕ => (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1))) :=
      hsum.of_nonneg_of_le (fun n => by positivity) hle
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
      have := hharm.mul_left 4
      simpa using this
    have h2 : Summable (fun n : ℕ => ((n : ℝ))⁻¹) := by
      rw [← summable_nat_add_iff 1]
      simpa [one_div] using h1
    exact Real.not_summable_natCast_inv h2
  · rw [← summable_nat_add_iff 1]
    have h2 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
    refine h2.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    apply one_div_le_one_div_of_le hpos
    have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul : ((n + 1 : ℕ) : ℝ) ≤ Real.pi * ((n + 1 : ℕ) : ℝ) := le_mul_of_one_le_left hn hpi
    nlinarith

end OMA.P_mo_132869

theorem OMA.solution : type_of% @OMA.S_mo_132869.main := OMA.P_mo_132869.solution
