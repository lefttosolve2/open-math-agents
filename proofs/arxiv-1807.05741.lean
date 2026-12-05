import OMAStatements.S_arxiv_1807_05741
import Mathlib

/-!
Every expectation is a finite sum over four or five explicit points, so each identity becomes a
polynomial identity in the square root of n and the parameters, which ring checks. For the fifth
absolute moment the sum equals 17/3 + 7 n kappa4 / 3, and nonnegativity of the masses at -1 and 1
gives n kappa4 at most 1.
-/

open OMA.S_arxiv_1807_05741 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05741.main := by
  refine ⟨fun n β => ?_, fun n κ₃ κ₄ => ?_⟩
  · have e1 : ∀ g : ℝ → ℝ, expect₁ n β g =
        (3 / 16 - Real.sqrt n * β / 6) * g (-3 / 2) + (5 / 16 + Real.sqrt n * β / 2) * g (-1 / 2) +
          (5 / 16 - Real.sqrt n * β / 2) * g (1 / 2) +
            (3 / 16 + Real.sqrt n * β / 6) * g (3 / 2) := by
      intro g
      unfold expect₁
      rw [Fin.sum_univ_four]
      rfl
    have e0 : ∑ i, mass₁ n β i =
        (3 / 16 - Real.sqrt n * β / 6) + (5 / 16 + Real.sqrt n * β / 2) +
          (5 / 16 - Real.sqrt n * β / 2) + (3 / 16 + Real.sqrt n * β / 6) := by
      rw [Fin.sum_univ_four]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [e0]
      ring
    · simp only [e1]
      ring
    · simp only [e1]
      ring
    · simp only [e1]
      ring
    · simp only [e1]
      ring
  · have e2 : ∀ g : ℝ → ℝ, expect₂ n κ₃ κ₄ g =
        (1 / 12 + (-2 * Real.sqrt n * κ₃ + n * κ₄) / 24) * g (-2) +
          (1 / 6 + (Real.sqrt n * κ₃ - n * κ₄) / 6) * g (-1) +
            (1 / 2 + n * κ₄ / 4) * g 0 +
              (1 / 6 - (Real.sqrt n * κ₃ + n * κ₄) / 6) * g 1 +
                (1 / 12 + (2 * Real.sqrt n * κ₃ + n * κ₄) / 24) * g 2 := by
      intro g
      unfold expect₂
      rw [Fin.sum_univ_five]
      rfl
    have e0 : ∑ i, mass₂ n κ₃ κ₄ i =
        (1 / 12 + (-2 * Real.sqrt n * κ₃ + n * κ₄) / 24) +
          (1 / 6 + (Real.sqrt n * κ₃ - n * κ₄) / 6) +
            (1 / 2 + n * κ₄ / 4) +
              (1 / 6 - (Real.sqrt n * κ₃ + n * κ₄) / 6) +
                (1 / 12 + (2 * Real.sqrt n * κ₃ + n * κ₄) / 24) := by
      rw [Fin.sum_univ_five]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e0]
      ring
    · simp only [e2]
      ring
    · simp only [e2]
      ring
    · simp only [e2, cumulant₃]
      ring
    · simp only [e2, cumulant₄]
      ring
    · intro hm
      have h1 : 0 ≤ 1 / 6 + (Real.sqrt n * κ₃ - n * κ₄) / 6 := hm 1
      have h3 : 0 ≤ 1 / 6 - (Real.sqrt n * κ₃ + n * κ₄) / 6 := hm 3
      have a2 : |(-2 : ℝ)| = 2 := by
        rw [abs_neg]
        exact abs_of_pos (by norm_num)
      have a1 : |(-1 : ℝ)| = 1 := by
        rw [abs_neg]
        exact abs_one
      have a0 : |(0 : ℝ)| = 0 := abs_zero
      have b1 : |(1 : ℝ)| = 1 := abs_one
      have b2 : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
      simp only [e2]
      rw [a2, a1, a0, b1, b2]
      linarith
