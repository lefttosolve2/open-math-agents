import Mathlib

/-!
# Amplitude equation for the phase-constrained Helmholtz equation

MathOverflow question 112045, exact amplitude reduction in answer 112071.
https://mathoverflow.net/a/112071

For a real phase satisfying the prescribed equation, the complex field solves
the Helmholtz equation precisely when its real amplitude solves the equation
obtained by removing the phase factor. The amplitude has the same decay as
the complex field at the limit where both coordinates tend to positive infinity.
-/

namespace OMA.S_mo_112045

open Filter Complex

noncomputable def phaseField (A g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  (A p : ℂ) * exp ((g p : ℂ) * I)

noncomputable def laplacian (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (deriv (fun x : ℝ => f (x, p.2))) p.1 +
    deriv (deriv (fun y : ℝ => f (p.1, y))) p.2

noncomputable def amplitudeTerm (A g : ℝ → ℝ) (t : ℝ) : ℂ :=
  ((deriv (deriv A) t : ℝ) : ℂ) + 2 * I * ((deriv g t : ℝ) : ℂ) * ((deriv A t : ℝ) : ℂ) +
    (I * ((deriv (deriv g) t : ℝ) : ℂ) - ((deriv g t : ℝ) : ℂ)^2) * (A t : ℂ)

noncomputable def amplitudeOperator (a : ℂ) (A g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  amplitudeTerm (fun x => A (x, p.2)) (fun x => g (x, p.2)) p.1 +
    amplitudeTerm (fun y => A (p.1, y)) (fun y => g (p.1, y)) p.2 + a * (A p : ℂ)

theorem main :
    ∀ (a : ℂ) (A g : ℝ × ℝ → ℝ)
      (L : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)) (h : ℝ × ℝ → ℝ),
      ContDiff ℝ 2 A → ContDiff ℝ 2 g → L g = h →
      (((∀ p, laplacian (phaseField A g) p + a * phaseField A g p = 0) ∧
        Tendsto (phaseField A g) (atTop : Filter (ℝ × ℝ)) (nhds 0)) ↔
      ((∀ p, amplitudeOperator a A g p = 0) ∧
        Tendsto A (atTop : Filter (ℝ × ℝ)) (nhds 0))) := by
  sorry

end OMA.S_mo_112045
