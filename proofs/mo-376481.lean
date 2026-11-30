import OMAStatements.S_mo_376481
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- Problem: non-negative bivariate polynomials in a rectangle (MathOverflow 376481)
-- Upstream: statements/mo-376481.lean (declaration OMA.S_mo_376481.main)
-- On [0,1]^2: (x - 1/2)^2 is non-negative but has no representation (evaluate at (1/2,1/2),
-- then at (0,0)); x has one but is not positive at (0,0).

namespace OMA.P376481

open OMA.S_mo_376481

theorem part1 :
    ¬ ∀ (a b c d : ℝ), a < b → c < d → ∀ g : MvPolynomial (Fin 2) ℝ,
        ((∀ x y : ℝ, a ≤ x → x ≤ b → c ≤ y → y ≤ d → 0 ≤ MvPolynomial.eval ![x, y] g) ↔
          Rep (fun t => 0 ≤ t) a b c d g) := by
  intro h
  have hg := (h 0 1 0 1 one_pos one_pos ((MvPolynomial.X 0 - MvPolynomial.C (1 / 2)) ^ 2)).1
    (fun x y _ _ _ _ => by rw [MvPolynomial.eval_pow]; exact sq_nonneg _)
  obtain ⟨S, co, hco, hrep⟩ := hg
  have h1 := hrep (1 / 2) (1 / 2)
  have h2 := hrep 0 0
  simp only [MvPolynomial.eval_pow, MvPolynomial.eval_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, Matrix.cons_val_zero] at h1 h2
  have hz : ∀ e ∈ S, co e = 0 := by
    have hnn : ∀ e ∈ S, 0 ≤ co e * ((1 / 2 : ℝ) - 0) ^ e.1 * (1 - (1 / 2 : ℝ)) ^ e.2.1 *
        ((1 / 2 : ℝ) - 0) ^ e.2.2.1 * (1 - (1 / 2 : ℝ)) ^ e.2.2.2 := by
      intro e he
      have : 0 ≤ co e := hco e he
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero]
      apply mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg this ?_) ?_) ?_) ?_ <;> positivity
    have hs := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by rw [← h1]; norm_num)
    intro e he
    have := hs e he
    have hp : (0 : ℝ) < ((1 / 2 : ℝ) - 0) ^ e.1 * (1 - (1 / 2 : ℝ)) ^ e.2.1 *
        ((1 / 2 : ℝ) - 0) ^ e.2.2.1 * (1 - (1 / 2 : ℝ)) ^ e.2.2.2 := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero]
      positivity
    have e2 : co e * (((1 / 2 : ℝ) - 0) ^ e.1 * (1 - (1 / 2 : ℝ)) ^ e.2.1 *
        ((1 / 2 : ℝ) - 0) ^ e.2.2.1 * (1 - (1 / 2 : ℝ)) ^ e.2.2.2) = 0 := by
      linear_combination this
    rcases mul_eq_zero.1 e2 with h | h
    · exact h
    · exact absurd h hp.ne'
  have h3 : ∑ e ∈ S, co e * ((0 : ℝ) - 0) ^ e.1 * (1 - (0 : ℝ)) ^ e.2.1 *
      ((0 : ℝ) - 0) ^ e.2.2.1 * (1 - (0 : ℝ)) ^ e.2.2.2 = 0 :=
    Finset.sum_eq_zero (fun e he => by rw [hz e he]; ring)
  rw [h3] at h2
  norm_num at h2

theorem part2 :
    ¬ ∀ (a b c d : ℝ), a < b → c < d → ∀ g : MvPolynomial (Fin 2) ℝ,
        ((∀ x y : ℝ, a ≤ x → x ≤ b → c ≤ y → y ≤ d → 0 < MvPolynomial.eval ![x, y] g) ↔
          Rep (fun t => 0 < t) a b c d g) := by
  intro h
  have hr : Rep (fun t => 0 < t) 0 1 0 1 (MvPolynomial.X 0) := by
    refine ⟨{(1, 0, 0, 0)}, fun _ => 1, fun _ _ => one_pos, fun x y => ?_⟩
    simp
  have := (h 0 1 0 1 one_pos one_pos (MvPolynomial.X 0)).2 hr 0 0 le_rfl zero_le_one le_rfl
    zero_le_one
  simp at this

end OMA.P376481

open OMA.P376481 in
theorem OMA.solution : type_of% @OMA.S_mo_376481.main := ⟨part1, part2⟩
