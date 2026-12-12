import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Spectrum of the tail of a harmonic oscillator

Source https://mathoverflow.net/questions/489670
Question by George Coote. Argument and formalization by @siddsg7.

The question requests quantitative bounds improving the uniform perturbation
estimate. Index from k = 1 with multiplicities. Write T for the kth ordinary
oscillator level (classically 2k−1), E for the corresponding tail level.
Use the Courant-Fischer definition, with real compactly supported C¹ test
functions as a form core. Real tests suffice for these real potentials,
by taking real eigenfunctions. For the Dirichlet interval the tests vanish
outside it. The source grants discreteness for the tail operator.

The main bounds require only the definitions of the two levels. In
particular for fixed index and fixed transition width the level has
order R⁻² as R increases. The constant C is independent of R, ε, V.
The scale a = 1 gives the original lower bound T−R². Optimizing a gives
the stated positive lower bound in the low-energy range.

We also give the sharper leading constant via two textbook inputs:
the Dirichlet interval spectrum and the finite square well spectrum.
For the latter the min-max levels after the bound states equal the
continuum threshold. Below threshold, matching the interior sinusoid
to the two decaying exponentials adds a phase of arcsin(p/R) at each
end for momentum p. Under these model formulas the last two explicit
bounds both have leading term (kπ/2R)² at fixed k and ε.
-/

namespace OMA.S_mo_489670

open MeasureTheory Real

def Trial (k : ℕ) (S : Set ℝ) (V : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ L : (Fin k → ℝ) →ₗ[ℝ] (ℝ → ℝ), Function.Injective L ∧
    ∀ c, c ≠ 0 → ContDiff ℝ 1 (L c) ∧ HasCompactSupport (L c) ∧
      (∀ x, x ∉ S → L c x = 0) ∧
      (∫ x : ℝ, (deriv (L c) x) ^ 2) +
        (∫ x : ℝ, (V x - t) * (L c x) ^ 2) < 0

def Level (k : ℕ) (S : Set ℝ) (V : ℝ → ℝ) (E : ℝ) : Prop :=
  ∀ t, E < t ↔ Trial k S V t

noncomputable def well (R x : ℝ) : ℝ := if R ≤ |x| then R ^ 2 else 0

def ModelSpectra (k : ℕ) (R : ℝ) : Prop :=
  (∀ b : ℝ, 0 < b →
    Level k {x | |x| ≤ b} (fun _ => 0) ((k * π / (2 * b)) ^ 2)) ∧
  (∃ w : ℝ, Level k Set.univ (well R) w ∧
    (w = R ^ 2 ∨ ∃ p : ℝ, 0 < p ∧ p < R ∧ w = p ^ 2 ∧
      2 * R * p + 2 * arcsin (p / R) = k * π))

def Claim : Prop :=
  ∀ (k : ℕ) (T : ℝ), 0 < k → Level k Set.univ (fun x => x ^ 2) T →
  ∃ C : ℝ, 0 < C ∧
  ∀ (R ε : ℝ) (V : ℝ → ℝ) (E : ℝ),
    0 < R → 0 < ε → ContDiff ℝ ⊤ V →
    (∀ x, 0 ≤ V x ∧ V x ≤ x ^ 2) →
    (∀ x, |x| ≤ R - ε → V x = 0) →
    (∀ x, R ≤ |x| → V x = x ^ 2) →
    Level k Set.univ V E →
    E ≤ T ∧
    (∀ a : ℝ, 0 < a → a ≤ 1 → a * T - a ^ 2 * R ^ 2 ≤ E) ∧
    (0 < T → T ≤ 2 * R ^ 2 → T ^ 2 / (4 * R ^ 2) ≤ E) ∧
    (ε < R → E ≤ C / (R - ε) ^ 2) ∧
    (ModelSpectra k R →
      min (R ^ 2) ((k * π / (2 * R + π / R)) ^ 2) ≤ E ∧
      (ε < R → E ≤ (k * π / (2 * (R - ε))) ^ 2))

theorem main : Claim := by
  sorry

end OMA.S_mo_489670
