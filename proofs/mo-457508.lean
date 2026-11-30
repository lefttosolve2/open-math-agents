import OMAStatements.S_mo_457508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_457508.main := by
  intro s hs
  have hε : 0 < (s - 1) / 2 := by linarith
  have ht : 1 < s - (s - 1) / 2 := by linarith
  have hsum : Summable (fun n : ℕ => (1 + 1 / ((s - 1) / 2)) * (1 / (n : ℝ) ^ (s - (s - 1) / 2))) :=
    (Real.summable_one_div_nat_rpow.2 ht).mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum
  · have h0 : (0 : ℚ) ≤ harmonic n := Finset.sum_nonneg (fun i _ => by positivity)
    have h0' : (0 : ℝ) ≤ (harmonic n : ℝ) := by exact_mod_cast h0
    positivity
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have ht0 : s - (s - 1) / 2 ≠ 0 := by linarith
      simp [Real.zero_rpow ht0]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < n := by linarith
      have h1 : (harmonic n : ℝ) ≤ 1 + Real.log n := harmonic_le_one_add_log n
      have h2 : Real.log n ≤ (n : ℝ) ^ ((s - 1) / 2) / ((s - 1) / 2) := Real.log_le_rpow_div hnpos.le hε
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ ((s - 1) / 2) := Real.one_le_rpow hn1 hε.le
      have hns : (0 : ℝ) < (n : ℝ) ^ s := Real.rpow_pos_of_pos hnpos s
      have key : (harmonic n : ℝ) ≤ (1 + 1 / ((s - 1) / 2)) * (n : ℝ) ^ ((s - 1) / 2) := by
        have e1 : (1 + 1 / ((s - 1) / 2)) * (n : ℝ) ^ ((s - 1) / 2) =
            (n : ℝ) ^ ((s - 1) / 2) + (n : ℝ) ^ ((s - 1) / 2) / ((s - 1) / 2) := by ring
        rw [e1]
        linarith
      have e : (1 + 1 / ((s - 1) / 2)) * (1 / (n : ℝ) ^ (s - (s - 1) / 2)) =
          (1 + 1 / ((s - 1) / 2)) * (n : ℝ) ^ ((s - 1) / 2) / (n : ℝ) ^ s := by
        rw [Real.rpow_sub hnpos, one_div_div ((n : ℝ) ^ s) ((n : ℝ) ^ ((s - 1) / 2)), mul_div_assoc]
      rw [e]
      exact div_le_div_of_nonneg_right key hns.le
