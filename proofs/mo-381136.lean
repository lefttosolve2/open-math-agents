import OMAStatements.S_mo_381136
import Mathlib

/-!
# Proof of MathOverflow 381136 (Normal variation of sphere mean curvature)

Proves `OMA.S_mo_381136.main`: for `n : ℕ` and `0 < r`, the derivative of
`u ↦ n / (r + u)` at `0` is `-n / r ^ 2`, and the exact quadratic remainder identity holds.
-/

namespace OMA.P_mo_381136

private lemma main_proof :
    ∀ (n : ℕ) (r : ℝ), 0 < r →
      HasDerivAt (fun u : ℝ => (n : ℝ) / (r + u)) (-(n : ℝ) / r ^ 2) 0 ∧
      (∀ u : ℝ, r + u ≠ 0 →
        (n : ℝ) / (r + u) - (n : ℝ) / r + ((n : ℝ) / r ^ 2) * u =
          (n : ℝ) * u ^ 2 / (r ^ 2 * (r + u))) := by
  intro n r hr
  refine ⟨?_, ?_⟩
  · have hden : HasDerivAt (fun u : ℝ => r + u) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add r
    have hdiv := (hasDerivAt_const (0 : ℝ) (n : ℝ)).div hden (by simpa using hr.ne')
    rwa [show (0 * (r + 0) - (n : ℝ) * 1) / (r + 0) ^ 2 = -(n : ℝ) / r ^ 2 by ring] at hdiv
  · intro u hu
    field_simp [hr.ne', hu]
    ring

end OMA.P_mo_381136

/-- Affirmative proof of `OMA.S_mo_381136.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_381136.main := OMA.P_mo_381136.main_proof
