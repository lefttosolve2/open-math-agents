import Mathlib

/-!
The question asks for L² uniform integrability in terms of Fourier coefficients. This file states the
classical identity linking L² norms to Fourier coefficients, Parseval's theorem on the circle ℝ/Tℤ:
Σ |f̂(n)|² = ∫ |f|² for every f in L².

Source: https://mathoverflow.net/questions/379540
-/

namespace OMA.S_mo_379540

open MeasureTheory

/-- Parseval's theorem on the circle. -/
theorem main : ∀ (T : ℝ) [Fact (0 < T)] (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))),
    ∑' i : ℤ, ‖fourierCoeff f i‖ ^ 2 = ∫ t : AddCircle T, ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  sorry

end OMA.S_mo_379540
