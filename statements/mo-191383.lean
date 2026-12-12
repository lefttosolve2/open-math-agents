import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Sharp trace, right inverse and loss of Poincaré on a half-cylinder
Source: https://mathoverflow.net/questions/191383

Use an L²-orthonormal Laplace eigenbasis on the compact cross-section.
Put a i=√(1+λᵢ). By Parseval the squared H¹ norm on the cylinder is
the sum of energy below with u the coefficient paths and v their weak
derivatives. The squared spectral H^{1/2} trace norm has weights a i.
The scalar H¹(0,∞) input is integration by parts on each mode: u²
has derivative 2uv in L¹ and its limit at infinity is zero since
u is square integrable. We prove trace boundedness by completing
squares and sum the exact energies of the linear exponential lift.

For the constant spatial mode the homogeneous gradient energy only
sees the time derivative. Arbitrarily slow decays disprove a uniform
L² Poincaré estimate on the whole space. This does not preclude a
gap on functions of zero cross-sectional mean.
-/

open MeasureTheory Set Real
namespace OMA.S_mo_191383

noncomputable def energy (a : ℝ) (u v : ℝ → ℝ) :=
  ∫ t in Ioi (0:ℝ), (v t)^2 + (a*u t)^2

noncomputable def lift (a b t : ℝ) := b*exp (-a*t)

theorem main : ∀ (a : ℕ → ℝ), (∀ i, 0 < a i) →
    (∀ (u v : ℕ → ℝ → ℝ) (E : ℝ),
      (∀ i, IntegrableOn (fun t => (v i t)^2+(a i*u i t)^2) (Ioi (0:ℝ))) →
      (∀ i, IntegrableOn (fun t => 2*u i t*v i t) (Ioi (0:ℝ))) →
      (∀ i, (∫ t in Ioi (0:ℝ), 2*u i t*v i t) = -(u i 0)^2) →
      HasSum (fun i => energy (a i) (u i) (v i)) E →
      Summable (fun i => a i*(u i 0)^2) ∧ (∑' i, a i*(u i 0)^2) ≤ E) ∧
    (∀ (b : ℕ → ℝ) (N : ℝ), HasSum (fun i => a i*(b i)^2) N →
      (∀ i, lift (a i) (b i) 0 = b i) ∧
      HasSum (fun i => energy (a i) (lift (a i) (b i)) (deriv (lift (a i) (b i)))) N) ∧
    ∀ C : ℝ, 0 ≤ C → ∃ r : ℝ, 0 < r ∧
      C * (∫ t in Ioi (0:ℝ), (deriv (lift r 1) t)^2) <
        ∫ t in Ioi (0:ℝ), (lift r 1 t)^2 := by
  sorry

end OMA.S_mo_191383
