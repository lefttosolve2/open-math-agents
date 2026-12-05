import OMAStatements.S_mo_356892
import Mathlib

lemma OMA.aux_factor_pos (b : Bool) : 0 < OMA.S_mo_356892.factor b := by
  cases b <;> norm_num [OMA.S_mo_356892.factor]

lemma OMA.aux_factor_le (b : Bool) : OMA.S_mo_356892.factor b ≤ 1 / 2 := by
  cases b <;> norm_num [OMA.S_mo_356892.factor]

lemma OMA.aux_run_succ (choose : ℕ → Bool) (r : ℝ) (n : ℕ) :
    OMA.S_mo_356892.run choose r (n + 1) =
      OMA.S_mo_356892.factor (choose n) * OMA.S_mo_356892.run choose r n := rfl

lemma OMA.aux_key (choose : ℕ → Bool) (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ OMA.S_mo_356892.run choose r n ∧
      OMA.S_mo_356892.run choose r n ≤ r * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [OMA.S_mo_356892.run, hr]
  | succ n ih =>
    have h1 := OMA.aux_factor_pos (choose n)
    have h2 := OMA.aux_factor_le (choose n)
    rw [OMA.aux_run_succ]
    refine ⟨mul_nonneg h1.le ih.1, ?_⟩
    calc OMA.S_mo_356892.factor (choose n) * OMA.S_mo_356892.run choose r n
        ≤ (1 / 2) * (r * (1 / 2 : ℝ) ^ n) := mul_le_mul h2 ih.2 ih.1 (by norm_num)
      _ = r * (1 / 2 : ℝ) ^ (n + 1) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_356892.main := by
  intro choose r hr
  have key := OMA.aux_key choose r hr.1
  refine ⟨fun n => ⟨(key n).1, ?_⟩, ?_, ?_⟩
  · have hp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    calc OMA.S_mo_356892.run choose r n ≤ r * (1 / 2 : ℝ) ^ n := (key n).2
      _ ≤ 1 * 1 := mul_le_mul hr.2 hp hp0 (by norm_num)
      _ = 1 := by norm_num
  · have h : Filter.Tendsto (fun n : ℕ => r * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul r
    exact squeeze_zero (fun n => (key n).1) (fun n => (key n).2) h
  · intro hr0 n
    induction n with
    | zero => exact hr0
    | succ n ih =>
      rw [OMA.aux_run_succ]
      exact mul_pos (OMA.aux_factor_pos (choose n)) ih
