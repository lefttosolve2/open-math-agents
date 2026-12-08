import OMAStatements.S_arxiv_2006_04195
import Mathlib

/-!
# arXiv 2006.04195: the quadratic has two positive real roots

Put `x = n`. Since `2x² - x - 1 = (2x+1)(x-1)`, `P n t = (x-1)(A t² - 2B t + C)` with
`A = 3(2x²-x+1)`, `B = (2x+1)(3x²-x+2)/x`, `C = (x+1)(2x+1)`, all positive.
The reduced discriminant `D = B² - AC` satisfies
`x² D = (2x+1)(12x⁵ - 6x⁴ + 20x³ + 2x² + 4x + 4) > 0`, so the roots `(B ∓ √D)/A` are distinct,
and `D < B²` makes the smaller one positive.
-/

namespace OMA.A2006_04195

open OMA.S_arxiv_2006_04195

theorem main_proof : type_of% @OMA.S_arxiv_2006_04195.main := by
  intro n hn
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := (n : ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  set A : ℝ := 3 * (2 * x ^ 2 - x + 1) with hA
  set B : ℝ := (2 * x + 1) * (3 * x ^ 2 - x + 2) / x with hB
  set C : ℝ := (x + 1) * (2 * x + 1) with hC
  set D : ℝ := B ^ 2 - A * C with hD
  have hApos : 0 < A := by rw [hA]; nlinarith
  have hBpos : 0 < B := by rw [hB]; apply div_pos _ hx0; nlinarith
  have hCpos : 0 < C := by rw [hC]; nlinarith
  have hDx : x ^ 2 * D = (2 * x + 1) * (12 * x ^ 5 - 6 * x ^ 4 + 20 * x ^ 3 + 2 * x ^ 2 + 4 * x + 4) := by
    rw [hD, hB, hA, hC]; field_simp; ring
  have hDpos : 0 < D := by
    have h1 : 0 < (2 * x + 1) * (12 * x ^ 5 - 6 * x ^ 4 + 20 * x ^ 3 + 2 * x ^ 2 + 4 * x + 4) := by
      apply mul_pos (by linarith)
      have : 0 < x ^ 4 := by positivity
      nlinarith [pow_pos hx0 3, pow_pos hx0 5]
    rw [← hDx] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  have hsq : Real.sqrt D < B := by
    rw [Real.sqrt_lt' hBpos]; rw [hD]; nlinarith [mul_pos hApos hCpos]
  have hs0 : 0 < Real.sqrt D := Real.sqrt_pos.2 hDpos
  have hss : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos.le
  have hP : ∀ t, P n t = (x - 1) * (A * t ^ 2 - 2 * B * t + C) := by
    intro t
    simp only [P]
    rw [← hxdef, hA, hB, hC]
    ring
  have hQ : ∀ t, (A * t - B) ^ 2 = D → A * t ^ 2 - 2 * B * t + C = 0 := by
    intro t ht
    have h1 : A * (A * t ^ 2 - 2 * B * t + C) = 0 := by
      have : A * (A * t ^ 2 - 2 * B * t + C) = (A * t - B) ^ 2 - D := by rw [hD]; ring
      rw [this, ht, sub_self]
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hApos.ne'
    · exact h
  refine ⟨(B - Real.sqrt D) / A, (B + Real.sqrt D) / A, div_pos (by linarith) hApos, ?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (by linarith) hApos
  · rw [hP, hQ _ (by rw [mul_div_cancel₀ _ hApos.ne']; linear_combination hss), mul_zero]
  · rw [hP, hQ _ (by rw [mul_div_cancel₀ _ hApos.ne']; linear_combination hss), mul_zero]

end OMA.A2006_04195

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_04195.main := OMA.A2006_04195.main_proof
