import OMAStatements.S_mse_3844642
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3844642.main := by
  intro n p q hp1 hpn hq1 hqn hpq
  have h2n : 2 ≤ n := by
    by_contra h
    apply hpq
    have e1 : p = 1 := by omega
    have e2 : q = 1 := by omega
    rw [e1, e2]
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hpn' : (p : ℝ) ≤ n := by exact_mod_cast hpn
  have hqn' : (q : ℝ) ≤ n := by exact_mod_cast hqn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2n
  have hpq0 : (0 : ℝ) < p * q := by positivity
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hD : (0 : ℝ) < ((n : ℝ) - 1) * n * (p * q) := mul_pos (mul_pos (by linarith) hn0) hpq0
  have key : ((p : ℝ) + q - 2) / (p * q) - (1 - 1 / n) = -(((n : ℝ) - p) * (n - q) + ((p : ℝ) - 1) * (q - 1) * (n - 2) * n) / (((n : ℝ) - 1) * n * (p * q)) := by
    field_simp
    ring
  have hA : 0 ≤ ((n : ℝ) - p) * (n - q) := mul_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ ((p : ℝ) - 1) * (q - 1) * (n - 2) * n :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  constructor
  · have : ((p : ℝ) + q - 2) / (p * q) - (1 - 1 / n) ≤ 0 := by
      rw [key]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
    linarith
  · intro h3n
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast h3n
    constructor
    · intro h
      have h0 : ((p : ℝ) + q - 2) / (p * q) - (1 - 1 / n) = 0 := by rw [h]; ring
      rw [key, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · have hA0 : ((n : ℝ) - p) * (n - q) = 0 := by linarith
        have hB0 : ((p : ℝ) - 1) * (q - 1) * (n - 2) * n = 0 := by linarith
        have hpq1 : (p : ℝ) = 1 ∨ (q : ℝ) = 1 := by
          rcases mul_eq_zero.mp hB0 with h | h
          · rcases mul_eq_zero.mp h with h | h
            · rcases mul_eq_zero.mp h with h | h
              · left; linarith
              · right; linarith
            · exfalso; linarith
          · exfalso; linarith
        have hpqn : (p : ℝ) = n ∨ (q : ℝ) = n := by
          rcases mul_eq_zero.mp hA0 with h | h
          · left; linarith
          · right; linarith
        have e1 : p = 1 ∨ q = 1 := by
          rcases hpq1 with h | h
          · left; exact_mod_cast h
          · right; exact_mod_cast h
        have e2 : p = n ∨ q = n := by
          rcases hpqn with h | h
          · left; exact_mod_cast h
          · right; exact_mod_cast h
        omega
      · exfalso; linarith
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · push_cast
        field_simp
        ring
      · push_cast
        field_simp
        ring
