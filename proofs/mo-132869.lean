import OMAStatements.S_mo_132869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_132869.main := by
  have hpi3 : (3:ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
  have hp2 : Real.pi ^ 2 < 10 := by nlinarith
  have hp9 : (9:ℝ) ≤ Real.pi ^ 2 := by nlinarith
  constructor
  · intro h
    apply Real.not_summable_one_div_natCast
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ (h.mul_left 4)
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hn2 : (1:ℝ) ≤ (n:ℝ) ^ 2 := by nlinarith
      have hexp : (Real.pi * (n:ℝ)) ^ 2 = Real.pi ^ 2 * (n:ℝ) ^ 2 := by ring
      have hs : Real.sqrt (1 + (Real.pi * (n:ℝ)) ^ 2) ≤ 4 * n := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [hexp]
        nlinarith [mul_nonneg (sub_nonneg.2 hp2.le) (sub_nonneg.2 hn2)]
      have hspos : 0 < Real.sqrt (1 + (Real.pi * (n:ℝ)) ^ 2) := by positivity
      calc (1:ℝ) / n = 4 * (1 / (4 * n)) := by field_simp
        _ ≤ 4 * (1 / Real.sqrt (1 + (Real.pi * (n:ℝ)) ^ 2)) := by gcongr
  · have hs : Summable (fun n : ℕ => 2 * (1 / (((n + 1 : ℕ) : ℝ)) ^ 2)) := by
      have h2 : Summable (fun n : ℕ => 1 / ((n : ℝ)) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      exact ((summable_nat_add_iff 1).mpr h2).mul_left 2
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hs
    intro n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hexp : (Real.pi * (n:ℝ)) ^ 2 = Real.pi ^ 2 * (n:ℝ) ^ 2 := by ring
    push_cast
    calc (1:ℝ) / (1 + (Real.pi * (n:ℝ)) ^ 2) ≤ 1 / (((n:ℝ) + 1) ^ 2 / 2) := by
          apply one_div_le_one_div_of_le (by positivity)
          rw [hexp]
          nlinarith [mul_nonneg (sub_nonneg.2 hp9) (sq_nonneg (n:ℝ)), sq_nonneg ((n:ℝ) - 1)]
      _ = 2 * (1 / ((n:ℝ) + 1) ^ 2) := by field_simp
