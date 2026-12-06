import OMAStatements.S_mo_261343
import Mathlib

/-!
# Proof of MathOverflow 261343 (Linear polynomial root in bounded interval)

Proves `OMA.S_mo_261343.main`: for `a₁ ≠ 0`, `a₁ * x + a₀ = 0` has a solution with
`|x| < r` if and only if `|a₀| < r * |a₁|`, using the unique root `x = -a₀ / a₁`.
-/

namespace OMA.P_mo_261343

private lemma main_proof :
    ∀ (a₀ a₁ r : ℝ), a₁ ≠ 0 →
      ((∃ x : ℝ, |x| < r ∧ a₁ * x + a₀ = 0) ↔ |a₀| < r * |a₁|) := by
  intro a₀ a₁ r ha₁
  have hpos : 0 < |a₁| := abs_pos.2 ha₁
  constructor
  · rintro ⟨x, hxr, hx⟩
    have hxeq : a₁ * x = -a₀ := by linarith
    have habs : |a₁| * |x| = |a₀| := by
      rw [← abs_mul, hxeq, abs_neg]
    rw [← habs, mul_comm |a₁| |x|]
    exact mul_lt_mul_of_pos_right hxr hpos
  · intro hlt
    refine ⟨-a₀ / a₁, ?_, ?_⟩
    · rw [abs_div, abs_neg]
      exact (div_lt_iff₀ hpos).2 hlt
    · field_simp [ha₁]
      ring

end OMA.P_mo_261343

/-- Affirmative proof of `OMA.S_mo_261343.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_261343.main := OMA.P_mo_261343.main_proof
