import OMAStatements.S_mo_356892
import Mathlib

/-!
Each factor lies in `(0, 1/2]`, so by induction `0 ≤ run n ≤ r * (1/2) ^ n`. This gives the bounds
in `[0, 1]`, the convergence to `0` by squeezing, and positivity when `r > 0` (a product of
positive numbers).
-/

theorem OMA.solution : type_of% @OMA.S_mo_356892.main := by
  intro choose r hr
  have hf : ∀ b : Bool, 0 < OMA.S_mo_356892.factor b ∧ OMA.S_mo_356892.factor b ≤ 1 / 2 := by
    intro b
    cases b
    · show (0 : ℝ) < 1 / 3 ∧ (1 : ℝ) / 3 ≤ 1 / 2
      constructor <;> norm_num
    · show (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 ≤ 1 / 2
      constructor <;> norm_num
  have hbound : ∀ n, 0 ≤ OMA.S_mo_356892.run choose r n
      ∧ OMA.S_mo_356892.run choose r n ≤ r * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨hr.1, ?_⟩
      show r ≤ r * (1 / 2) ^ 0
      rw [pow_zero, mul_one]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := hf (choose n)
      refine ⟨mul_nonneg h1.le ih.1, ?_⟩
      calc OMA.S_mo_356892.factor (choose n) * OMA.S_mo_356892.run choose r n
          ≤ (1 / 2) * (r * (1 / 2) ^ n) := mul_le_mul h2 ih.2 ih.1 (by norm_num)
        _ = r * (1 / 2) ^ (n + 1) := by ring
  refine ⟨fun n => ⟨(hbound n).1, ?_⟩, ?_, ?_⟩
  · calc OMA.S_mo_356892.run choose r n ≤ r * (1 / 2) ^ n := (hbound n).2
      _ ≤ 1 * 1 := mul_le_mul hr.2 (pow_le_one₀ (by norm_num) (by norm_num))
          (by positivity) (by norm_num)
      _ = 1 := by norm_num
  · refine squeeze_zero (fun n => (hbound n).1) (fun n => (hbound n).2) ?_
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)).const_mul r
    simpa using h
  · intro hr0 n
    induction n with
    | zero => exact hr0
    | succ n ih => exact mul_pos (hf (choose n)).1 ih
