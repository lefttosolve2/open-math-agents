import OMAReductions.R_oeis_a225053_R1

-- Step oeis-a225053.R1.H2: e ^ e ^ e is not an integer.
-- It lies strictly between 3814279 and 3814280: Mathlib bounds e to nine decimals
-- (exp_one_gt_d9, exp_one_lt_d9); Taylor partial sums then bound e ^ e and e ^ (e ^ e).

open Real Finset

namespace OMA.A225053H2

lemma tower_three : OMA.S_oeis_a225053.tower 3 = exp (exp (exp 1)) := rfl

lemma exp_split (x : ℝ) (k : ℕ) : exp x = exp 1 ^ k * exp (x - k) := by
  rw [exp_one_pow, ← exp_add]
  ring_nf

lemma ee_lower : (37885655593 / 2500000000 : ℝ) ≤ exp (exp 1) := by
  have he := exp_one_gt_d9
  have h1 : (2.7182818283 : ℝ) ^ 2 ≤ exp 1 ^ 2 := by gcongr
  have h2 : ∑ i ∈ range 14, ((2.7182818283 : ℝ) - 2) ^ i / i.factorial ≤ exp (exp 1 - 2) := by
    calc ∑ i ∈ range 14, ((2.7182818283 : ℝ) - 2) ^ i / i.factorial
        ≤ exp ((2.7182818283 : ℝ) - 2) := sum_le_exp_of_nonneg (by norm_num) 14
      _ ≤ exp (exp 1 - 2) := exp_le_exp.mpr (by linarith)
  rw [exp_split (exp 1) 2]
  push_cast
  calc (37885655593 / 2500000000 : ℝ)
      ≤ (2.7182818283 : ℝ) ^ 2 * ∑ i ∈ range 14, ((2.7182818283 : ℝ) - 2) ^ i / i.factorial := by
        simp only [sum_range_succ, sum_range_zero, Nat.factorial]
        norm_num
    _ ≤ exp 1 ^ 2 * exp (exp 1 - 2) := by
        apply mul_le_mul h1 h2 (by positivity) (by positivity)

lemma ee_upper : exp (exp 1) ≤ (37885655613 / 2500000000 : ℝ) := by
  have he := exp_one_lt_d9
  have h0 : 0 ≤ exp 1 - 2 := by linarith [exp_one_gt_d9]
  have h1 : exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 := by gcongr
  have h2 : exp (exp 1 - 2) ≤ ∑ i ∈ range 14, ((2.7182818286 : ℝ) - 2) ^ i / i.factorial +
      ((2.7182818286 : ℝ) - 2) ^ 14 * (14 + 1) / ((Nat.factorial 14 : ℕ) * 14) := by
    calc exp (exp 1 - 2) ≤ exp ((2.7182818286 : ℝ) - 2) := exp_le_exp.mpr (by linarith)
      _ ≤ _ := Real.exp_bound' (by norm_num) (by norm_num) (by norm_num)
  rw [exp_split (exp 1) 2]
  push_cast
  calc exp 1 ^ 2 * exp (exp 1 - 2)
      ≤ (2.7182818286 : ℝ) ^ 2 * (∑ i ∈ range 14, ((2.7182818286 : ℝ) - 2) ^ i / i.factorial +
      ((2.7182818286 : ℝ) - 2) ^ 14 * (14 + 1) / ((Nat.factorial 14 : ℕ) * 14)) := by
        apply mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ (37885655613 / 2500000000 : ℝ) := by
        simp only [sum_range_succ, sum_range_zero, Nat.factorial]
        norm_num

lemma t3_lower : (3814279 : ℝ) < exp (exp (exp 1)) := by
  have he := exp_one_gt_d9
  have hl := ee_lower
  have h1 : (2.7182818283 : ℝ) ^ 15 ≤ exp 1 ^ 15 := by gcongr
  have h2 : ∑ i ∈ range 8, ((37885655593 / 2500000000 : ℝ) - 15) ^ i / i.factorial ≤
      exp (exp (exp 1) - 15) := by
    calc ∑ i ∈ range 8, ((37885655593 / 2500000000 : ℝ) - 15) ^ i / i.factorial
        ≤ exp ((37885655593 / 2500000000 : ℝ) - 15) := sum_le_exp_of_nonneg (by norm_num) 8
      _ ≤ exp (exp (exp 1) - 15) := exp_le_exp.mpr (by linarith)
  rw [exp_split (exp (exp 1)) 15]
  push_cast
  calc (3814279 : ℝ)
      < (2.7182818283 : ℝ) ^ 15 * ∑ i ∈ range 8, ((37885655593 / 2500000000 : ℝ) - 15) ^ i / i.factorial := by
        simp only [sum_range_succ, sum_range_zero, Nat.factorial]
        norm_num
    _ ≤ exp 1 ^ 15 * exp (exp (exp 1) - 15) := by
        apply mul_le_mul h1 h2 (by positivity) (by positivity)

lemma t3_upper : exp (exp (exp 1)) < (3814280 : ℝ) := by
  have he := exp_one_lt_d9
  have hu := ee_upper
  have hl := ee_lower
  have h1 : exp 1 ^ 15 ≤ (2.7182818286 : ℝ) ^ 15 := by gcongr
  have h2 : exp (exp (exp 1) - 15) ≤ ∑ i ∈ range 8, ((37885655613 / 2500000000 : ℝ) - 15) ^ i / i.factorial +
      ((37885655613 / 2500000000 : ℝ) - 15) ^ 8 * (8 + 1) / ((Nat.factorial 8 : ℕ) * 8) := by
    calc exp (exp (exp 1) - 15) ≤ exp ((37885655613 / 2500000000 : ℝ) - 15) :=
          exp_le_exp.mpr (by linarith)
      _ ≤ _ := Real.exp_bound' (by norm_num) (by norm_num) (by norm_num)
  rw [exp_split (exp (exp 1)) 15]
  push_cast
  calc exp 1 ^ 15 * exp (exp (exp 1) - 15)
      ≤ (2.7182818286 : ℝ) ^ 15 * (∑ i ∈ range 8, ((37885655613 / 2500000000 : ℝ) - 15) ^ i / i.factorial +
      ((37885655613 / 2500000000 : ℝ) - 15) ^ 8 * (8 + 1) / ((Nat.factorial 8 : ℕ) * 8)) := by
        apply mul_le_mul h1 h2 (by positivity) (by positivity)
    _ < (3814280 : ℝ) := by
        simp only [sum_range_succ, sum_range_zero, Nat.factorial]
        norm_num

end OMA.A225053H2

theorem OMA.solution : OMA.R_oeis_a225053_R1.H2 := by
  intro z hz
  rw [OMA.A225053H2.tower_three] at hz
  have h1 := OMA.A225053H2.t3_lower
  have h2 := OMA.A225053H2.t3_upper
  rw [hz] at h1 h2
  have a : (3814279 : ℤ) < z := by exact_mod_cast h1
  have b : z < (3814280 : ℤ) := by exact_mod_cast h2
  omega
