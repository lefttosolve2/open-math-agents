import OMAStatements.S_arxiv_1905_11390
import Mathlib

open OMA.S_arxiv_1905_11390

namespace OMA.P_arxiv_1905_11390
end OMA.P_arxiv_1905_11390

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_11390.main := by
  intro q t γ hq ht hγ
  rw [not_le]
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set A : ℝ := (q : ℝ) ^ t with hA
  set B : ℝ := (q : ℝ) ^ (γ * t) with hB
  have hAB : (q : ℝ) ^ (γ * t + t) = B * A := by rw [pow_add]
  rw [hAB]
  -- A = q^t ≥ q^2 ≥ 4, and A − q − 1 ≥ 1
  have hA2 : (q : ℝ) ^ 2 ≤ A := pow_le_pow_right₀ (by linarith) ht
  have hA4 : 4 ≤ A := by nlinarith
  have hD : 1 ≤ A - q - 1 := by nlinarith
  -- B = A^γ ≥ A^3
  have hBA : A ^ 3 ≤ B := by
    rw [hB, mul_comm, pow_mul, ← hA]
    exact pow_le_pow_right₀ (by linarith) hγ
  have hB0 : 0 ≤ B := by positivity
  set D : ℝ := A - q - 1 with hDdef
  have hDA : D ≤ A := by linarith
  have h1 : 4 * A ^ 2 ≤ B := by nlinarith
  have h2 : 4 * A ^ 2 * B ≤ B * B := by nlinarith
  have h3 : A ^ 2 ≤ B := by nlinarith
  have h4 : D ^ 2 ≤ A ^ 2 := by nlinarith
  have h5 : 0 ≤ A * B := by positivity
  nlinarith [mul_nonneg h5 (by linarith : (0 : ℝ) ≤ A - 1)]
