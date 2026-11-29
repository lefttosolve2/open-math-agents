import OMAStatements.S_oeis_a234521
import Mathlib

namespace OMA.A234521Proof

open OMA.S_oeis_a234521

lemma sig1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
lemma sig2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
lemma sig3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
lemma sig4 : ArithmeticFunction.sigma 1 4 = 7 := by decide

/-- 3 is highly abundant: sigma(1) = 1 and sigma(2) = 3 are below sigma(3) = 4. -/
lemma ha3 : HighlyAbundant 3 := by
  refine ⟨by norm_num, fun m hm hm3 => ?_⟩
  interval_cases m
  · rw [sig1, sig3]; norm_num
  · rw [sig2, sig3]; norm_num

/-- `k(3) = 4^(1/3) < 7^(1/4) = k(4)`, since `4^4 = 256 < 343 = 7^3`. -/
lemma k3_lt_k4 : k 3 < k 4 := by
  unfold k
  rw [sig3, sig4]
  have e3 : ((4 : ℕ) : ℝ) ^ ((1 : ℝ) / ((3 : ℕ) : ℝ)) = ((4 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 12) := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have e4 : ((7 : ℕ) : ℝ) ^ ((1 : ℝ) / ((4 : ℕ) : ℝ)) = ((7 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 12) := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  rw [e3, e4]
  apply Real.rpow_lt_rpow (by positivity) _ (by norm_num)
  norm_num

/-- 3 is highly abundant, but 4 precedes it in A234519, so 3 is not a record term. -/
theorem main_disproof : ¬ (∀ n : ℕ, HighlyAbundant n → IsTerm n) := by
  intro h
  have := (h 3 ha3).2 4 (by norm_num) k3_lt_k4
  omega

end OMA.A234521Proof

open OMA.A234521Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a234521.main) := main_disproof
