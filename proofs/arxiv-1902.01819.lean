import OMAStatements.S_arxiv_1902_01819
import Mathlib

open Polynomial OMA.S_arxiv_1902_01819

theorem OMA.inv1902 (n : ℕ) : Coef n 5 = 0 ∧ Coef n 2 = -(X-1) * Coef n 4 ∧
    Coef n 1 = -(X-1) * Coef n 3 := by
  induction n with
  | zero => simp [Coef]
  | succ n ih =>
    obtain ⟨h5, h2, h1⟩ := ih
    simp only [Coef, Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h2
    · linear_combination X * h1 + (X-1)^2 * X * h5 - (X-1)^2 * h2
    · linear_combination X^2 * h5

theorem OMA.pal1902 (q : ℚ) (hq : q ≠ 0) (n : ℕ) :
    aeval q (Coef n 0) = q ^ (2 * n) * aeval q⁻¹ (Coef n 0) ∧
    q^2 * aeval q (Coef n 3) = q ^ (2 * n) * aeval q⁻¹ (Coef n 3) ∧
    q^2 * aeval q (Coef n 4) = q ^ (2 * n) * aeval q⁻¹ (Coef n 4) := by
  induction n with
  | zero => simp [Coef]
  | succ n ih =>
    obtain ⟨h0, h3, h4⟩ := ih
    obtain ⟨i5, i2, i1⟩ := OMA.inv1902 n
    have e1 : (Coef (n+1) 0) = X ^ 2 * Coef n 4 + X * (X - 1)^2 * Coef n 3 := by
      simp only [Coef, Matrix.cons_val]
      rw [i1]; ring
    have e3 : (Coef (n+1) 3) = Coef n 0 - (X - 1)^2 * Coef n 3 := by
      simp only [Coef, Matrix.cons_val]
      rw [i1]; ring
    have e4 : (Coef (n+1) 4) = X * Coef n 3 := by
      simp only [Coef, Matrix.cons_val]
      rw [i2, i5]; ring
    rw [e1, e3, e4]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_one]
    have hr : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
    set a := aeval q (Coef n 0)
    set b := aeval q (Coef n 3)
    set c := aeval q (Coef n 4)
    set A := aeval q⁻¹ (Coef n 0)
    set B := aeval q⁻¹ (Coef n 3)
    set C := aeval q⁻¹ (Coef n 4)
    set r := q⁻¹
    set Q := q ^ (2*n)
    have hQ : q ^ (2 * (n+1)) = Q * q^2 := by rw [show 2*(n+1) = 2*n+2 by ring, pow_add]
    rw [hQ]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (q^2*r*(r - 1)^2) * h3 + (q^2*r^2) * h4
        + (-q*(b*q^2*r^2 - 2*b*q^2*r + b*q^2 + b*q*r - 2*b*q + b + c*q^2*r + c*q)) * hr
    · linear_combination q^2 * h0 + (-q^2*(r - 1)^2) * h3 + (b*q^2*(q*r - 2*q + 1)) * hr
    · linear_combination (q^2*r) * h3 + (-b*q^3) * hr

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01819.main := by
  intro n hn q hq
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h0, h3, h4⟩ := OMA.pal1902 q hq (m+1)
  obtain ⟨-, i2, i1⟩ := OMA.inv1902 (m+1)
  have hr : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  have e1 : 2 * (m+1) - 1 = 2*m+1 := by omega
  have e2 : 2 * (m+1) - 2 = 2*m := by omega
  have e3 : 2 * (m+1) = 2*m+2 := by omega
  rw [e1, e2]
  rw [e3] at h3 h4
  have hq2 : q^2 ≠ 0 := pow_ne_zero 2 hq
  have b3 : aeval q (Coef (m+1) 3) = q ^ (2*m) * aeval q⁻¹ (Coef (m+1) 3) := by
    apply mul_left_cancel₀ hq2; rw [h3]; ring
  have b4 : aeval q (Coef (m+1) 4) = q ^ (2*m) * aeval q⁻¹ (Coef (m+1) 4) := by
    apply mul_left_cancel₀ hq2; rw [h4]; ring
  refine ⟨h0, ?_, ?_, b3, b4⟩
  · rw [i1]
    simp only [map_neg, map_sub, map_mul, aeval_X, map_one]
    linear_combination (-(q-1)) * b3 + (-(q^(2*m)) * aeval q⁻¹ (Coef (m+1) 3)) * hr
  · rw [i2]
    simp only [map_neg, map_sub, map_mul, aeval_X, map_one]
    linear_combination (-(q-1)) * b4 + (-(q^(2*m)) * aeval q⁻¹ (Coef (m+1) 4)) * hr
