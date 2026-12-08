import Mathlib

/-!
# A double integral against the weight exp(a cos x) exp(a cos y)
Source: https://mathoverflow.net/questions/412017

The asker wants the value of the double integral over [0, 2 pi]^2 of the circular distance
between x and y (the quantity min(|x - y|, 2 pi - |x - y|), which is the intended reading of the
minimum written in the question) against exp(a cos x) exp(a cos y), for real a.

The claim below evaluates it in closed form:
  I(a) = (pi / 2) * c_0^2 - (4 / pi) * sum_{m >= 0} c_{2m+1}^2 / (2m+1)^2,
where c_k = int_0^{2 pi} exp(a cos x) cos(k x) dx = 2 pi I_k(a) (I_k the modified Bessel function).
The proof expands the circular distance in its cosine series (odd harmonics only).
-/

namespace OMA.S_mo_412017

theorem main : ∀ a : ℝ,
    ∫ x in (0:ℝ)..2 * Real.pi, ∫ y in (0:ℝ)..2 * Real.pi,
        min |x - y| (2 * Real.pi - |x - y|) * (Real.exp (a * Real.cos x) * Real.exp (a * Real.cos y))
      = Real.pi / 2 * (∫ x in (0:ℝ)..2 * Real.pi, Real.exp (a * Real.cos x)) ^ 2
        - 4 / Real.pi * ∑' m : ℕ,
            (∫ x in (0:ℝ)..2 * Real.pi,
                Real.exp (a * Real.cos x) * Real.cos ((2 * (m:ℝ) + 1) * x)) ^ 2
              / (2 * (m:ℝ) + 1) ^ 2 := by
  sorry

end OMA.S_mo_412017
