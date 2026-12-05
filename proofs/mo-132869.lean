import OMAStatements.S_mo_132869
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_132869.main := ⟨fun h => by
    have hcmp : ∀ n : ℕ, (1/4 : ℝ) * (1 / ((n : ℝ) + 1))
        ≤ 1 / Real.sqrt (1 + (Real.pi * (n : ℝ))^2) := by
      intro n
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have hpi : Real.pi * (n:ℝ) ≤ 4 * (n:ℝ) := mul_le_mul_of_nonneg_right Real.pi_le_four hn
      have h0 : 0 ≤ Real.pi * (n:ℝ) := mul_nonneg Real.pi_pos.le hn
      have hsq : (Real.pi * (n:ℝ))^2 ≤ (4 * (n:ℝ))^2 := pow_le_pow_left₀ h0 hpi 2
      have hs : Real.sqrt (1 + (Real.pi * (n:ℝ))^2) ≤ 4 * ((n:ℝ) + 1) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have hpos : 0 < Real.sqrt (1 + (Real.pi * (n:ℝ))^2) := Real.sqrt_pos.mpr (by positivity)
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le hpos hs
    have h1 : Summable (fun n : ℕ => (1/4 : ℝ) * (1 / ((n : ℝ) + 1))) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hcmp h
    have h2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) :=
      (summable_mul_left_iff (by norm_num : (1/4 : ℝ) ≠ 0)).mp h1
    have h3 : Summable (fun n : ℕ => (fun m : ℕ => 1 / (m : ℝ)) (n + 1)) := by
      refine h2.congr (fun n => ?_)
      show 1 / ((n : ℝ) + 1) = 1 / (((n + 1 : ℕ) : ℝ))
      rw [Nat.cast_add_one]
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun m : ℕ => 1 / (m : ℝ)) 1).mp h3), by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    have h2 : Summable (fun n : ℕ => (1 / ((n : ℝ)+1))^2) := by
      refine h.congr (fun n => ?_)
      push_cast
      rw [div_pow, one_pow]
    have key : ∀ n : ℕ, 1 / (1 + (Real.pi * (((n + 1 : ℕ)) : ℝ))^2) ≤ (1 / ((n : ℝ)+1))^2 := by
      intro n
      rw [Nat.cast_add_one, one_div_pow]
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have hp : (1:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      have h1 : (n:ℝ) + 1 ≤ Real.pi * ((n:ℝ) + 1) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hp) (by linarith : (0:ℝ) ≤ (n:ℝ) + 1)]
      have h3 : ((n:ℝ) + 1)^2 ≤ (Real.pi * ((n:ℝ) + 1))^2 :=
        pow_le_pow_left₀ (by linarith) h1 2
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h4 : Summable (fun n : ℕ => (fun m : ℕ => 1 / (1 + (Real.pi * (m : ℝ))^2)) (n + 1)) :=
      Summable.of_nonneg_of_le (fun n => by
        show (0:ℝ) ≤ 1 / (1 + (Real.pi * (((n + 1 : ℕ)) : ℝ))^2)
        positivity) key h2
    exact (summable_nat_add_iff (f := fun m : ℕ => 1 / (1 + (Real.pi * (m : ℝ))^2)) 1).mp h4⟩
