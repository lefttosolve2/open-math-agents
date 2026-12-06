import OMAStatements.S_mo_297439
import Mathlib

/-!
# Complex norm-squared identity (MathOverflow 297439)

Verifies `(|z|² - |w|²)² + (2 Re(z w̄))² + (2 Im(z w̄))² = (|z|² + |w|²)²` by expanding
`Complex.normSq`, `(z * star w).re`, and `(z * star w).im` into real and imaginary parts
and closing by `ring`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_297439.main := by
  intro z w
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, RCLike.star_def]
  ring
