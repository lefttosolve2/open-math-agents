import OMAStatements.S_mo_52355
import Mathlib

-- With [k] = (q^(2k) - 1) / (q^(k-1) (q^2 - 1)):
-- [2][3]/[6] = q^2 (q^4 - 1)(q^6 - 1) / ((q^2 - 1)(q^12 - 1)) = q^2 / (q^4 - q^2 + 1).

open OMA.S_mo_52355 in
theorem OMA.solution : type_of% @OMA.S_mo_52355.main := by
  intro q h0 h1 hm1
  have hq2 : q ^ 2 - 1 ≠ 0 := by
    intro h
    have : (q - 1) * (q + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · exact h1 (by linarith)
    · exact hm1 (by linarith)
  have hq2pos : 0 < q ^ 2 := by positivity
  have hD : 1 - q ^ 2 + q ^ 4 ≠ 0 := by nlinarith [sq_nonneg (q ^ 2 - 1)]
  have hq2p : q ^ 2 + 1 ≠ 0 := by positivity
  have key : ∀ k : ℕ, qint k q = (q ^ (2 * k) - 1) / (q ^ k * (q - q⁻¹)) := by
    intro k
    unfold qint
    have hk : q ^ k ≠ 0 := pow_ne_zero k h0
    rw [div_eq_div_iff_comm]
    field_simp
    ring
  have hsub : q - q⁻¹ = (q ^ 2 - 1) / q := by field_simp
  have h12 : q ^ (2 * 6) - 1 ≠ 0 := by
    have : q ^ (2 * 6) - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) * (1 - q ^ 2 + q ^ 4) * (q ^ 4 + q ^ 2 + 1) := by
      ring
    rw [this]
    have h4 : q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hq2 hq2p) hD) h4
  rw [key 2, key 3, key 6, hsub]
  rw [div_eq_div_iff (by
    apply div_ne_zero h12
    exact mul_ne_zero (pow_ne_zero 6 h0) (div_ne_zero hq2 h0)) hD]
  field_simp
  ring
