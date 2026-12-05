import OMAStatements.S_mo_376132
import Mathlib

/-!
# Proof of MathOverflow 376132 (Elliptic PDE example with zero solution)

Proves `OMA.S_mo_376132.main` by taking `u = up = un = 0`, which is smooth with compact
support, solves `-deriv (deriv u) x = 0` everywhere, and has empty positivity set
distinct from `Set.Ioo (-1) 1`.
-/

namespace OMA.P_mo_376132

private lemma main_proof :
    ∃ u up un : ℝ → ℝ,
      ContDiff ℝ ⊤ u ∧ HasCompactSupport u ∧
      (∀ x, 0 ≤ up x ∧ 0 ≤ un x ∧ u x = up x + un x) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, -deriv (deriv u) x = (up x) ^ 3) ∧
      (∀ x ∈ Set.Ioo (-2 : ℝ) 2 \ Set.Icc (-1 : ℝ) 1,
        -deriv (deriv u) x = (un x) ^ 3) ∧
      Set.Ioo (-1 : ℝ) 1 ⊆ Set.Ioo (-2 : ℝ) 2 ∧
      Set.Ioo (-1 : ℝ) 1 ≠ {x | u x > 0} := by
  refine ⟨0, 0, 0, contDiff_const, HasCompactSupport.zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    norm_num
  · intro x _
    have h0 : deriv (0 : ℝ → ℝ) = 0 := funext fun y => deriv_const y (0 : ℝ)
    rw [h0]
    simp
  · intro x _
    have h0 : deriv (0 : ℝ → ℝ) = 0 := funext fun y => deriv_const y (0 : ℝ)
    rw [h0]
    simp
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro h
    have hmem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
    rw [h] at hmem
    simp at hmem

end OMA.P_mo_376132

/-- Affirmative proof of `OMA.S_mo_376132.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_376132.main := OMA.P_mo_376132.main_proof
