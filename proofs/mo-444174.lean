import OMAStatements.S_mo_444174
import Mathlib.Tactic

/-!
# Disproof for MathOverflow 444174 (Co-Stokes identity sign mismatch)

We disprove `OMA.S_mo_444174.main` on the interval `[0, 1]` with `f = id`:
since `deriv id x = 1` everywhere, the left-hand side evaluates to
`∫ x in (0 : ℝ)..1, -(1 : ℝ) = -1`, whereas `id 1 - id 0 = 1`.
-/

/-- Disproves the sign-mismatched co-Stokes identity `OMA.S_mo_444174.main`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444174.main) := by
  intro hmain
  have h := hmain 0 1 zero_lt_one id contDiff_id
  have hderiv : ∀ x : ℝ, -deriv id x = (-1 : ℝ) := fun x => by simp
  simp_rw [hderiv] at h
  norm_num at h
