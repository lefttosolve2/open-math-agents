import OMAStatements.S_mo_235586
import Mathlib

/-!
# Proof of MathOverflow 235586 (Descent of real affine maps to R / Z)

Proves `OMA.S_mo_235586.main`: an affine map `x ↦ a * x + b` descends across integer
translates (`x - y ∈ ℤ → (a * x + b) - (a * y + b) ∈ ℤ`) if and only if `a ∈ ℤ`.
-/

namespace OMA.P_mo_235586

private lemma main_proof :
    ∀ a b : ℝ,
      (∀ x y : ℝ, (∃ n : ℤ, x - y = n) → ∃ n : ℤ, (a * x + b) - (a * y + b) = n) ↔
      (∃ k : ℤ, a = k) := by
  intro a b
  constructor
  · intro h
    rcases h 1 0 ⟨1, by norm_num⟩ with ⟨k, hk⟩
    exact ⟨k, by simpa using hk⟩
  · rintro ⟨k, rfl⟩ x y ⟨n, hn⟩
    refine ⟨k * n, ?_⟩
    push_cast
    calc
      ((k : ℝ) * x + b) - ((k : ℝ) * y + b) = (k : ℝ) * (x - y) := by ring
      _ = (k : ℝ) * (n : ℝ) := by rw [hn]

end OMA.P_mo_235586

/-- Affirmative proof of `OMA.S_mo_235586.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_235586.main := OMA.P_mo_235586.main_proof
