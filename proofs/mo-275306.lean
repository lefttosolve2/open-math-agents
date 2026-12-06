import OMAStatements.S_mo_275306

/-!
# Proof of OMA.S_mo_275306.main

Evaluates both power-law interval integrals on `(0, N)` for `0 < alpha < 1` and `0 < N`
via `integral_rpow`, then simplifies `N * N^(1-alpha) / (1-alpha) - N^(2-alpha) / (2-alpha)`.
-/

namespace OMA.P_mo_275306

open OMA.S_mo_275306

theorem main : ∀ (alpha N : ℝ) (ha0 : 0 < alpha) (ha1 : alpha < 1) (hN : 0 < N),
    N * (∫ x in (0 : ℝ)..N, x ^ (-alpha)) -
        (∫ x in (0 : ℝ)..N, x ^ (1 - alpha)) =
      N ^ (2 - alpha) / ((1 - alpha) * (2 - alpha)) := by
  intro alpha N ha0 ha1 hN
  have hI1 : ∫ x in (0 : ℝ)..N, x ^ (-alpha) = N ^ (-alpha + 1) / (-alpha + 1) := by
    rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
  have hI2 : ∫ x in (0 : ℝ)..N, x ^ (1 - alpha) = N ^ (1 - alpha + 1) / (1 - alpha + 1) := by
    rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
  rw [hI1, hI2]
  have hrpow1 : -alpha + 1 = 1 - alpha := by ring
  have hrpow2 : 1 - alpha + 1 = 2 - alpha := by ring
  have hNmul : N * N ^ (1 - alpha) = N ^ (2 - alpha) := by
    rw [show 2 - alpha = 1 + (1 - alpha) by ring, Real.rpow_add hN, Real.rpow_one]
  rw [hrpow1, hrpow2, mul_div_assoc', hNmul]
  have h1a : 1 - alpha ≠ 0 := by linarith
  have h2a : 2 - alpha ≠ 0 := by linarith
  field_simp [h1a, h2a]
  ring

end OMA.P_mo_275306

theorem OMA.solution : type_of% @OMA.S_mo_275306.main :=
  OMA.P_mo_275306.main
