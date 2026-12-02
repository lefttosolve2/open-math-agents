import Mathlib

/-!
Source: https://mathoverflow.net/questions/384371

The question asks for analogues of the mean and variance on the hyperbolic
plane that lead to a maximum entropy law. Use the hyperboloid first moment.
Its future unit direction is the mean and its Lorentz length minus one is
the dispersion v. Choose the prescribed mean as the origin of a hyperbolic
polar frame. For geodesic radius r and angle θ put z = 2 sinh(r/2) exp(iθ).
Hyperbolic area is ordinary plane area in this chart, since for ρ = |z|
one has ρ dρ = sinh(r) dr. The time coordinate is 1 + cost z = cosh r and
the spatial coordinate is spatial z = sinh(r) exp(iθ). Thus exactly the
given mean and dispersion are expressed by the two first moment constraints.

Entropy is differential entropy relative to hyperbolic area. Its value is
minus infinity when the density times its logarithm is not integrable.
The theorem verifies integrability of the negative part of that product for
every feasible density, so this convention gives its ordinary extended
integral. The unique maximum and its value are explicit for every v > 0.
There is no posted MathOverflow answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_384371

open MeasureTheory Real

noncomputable def cost (z : ℂ) : ℝ := ‖z‖^2 / 2

noncomputable def spatial (z : ℂ) : ℂ := Real.sqrt (1 + ‖z‖^2/4) • z

noncomputable def density (v : ℝ) (z : ℂ) : ℝ :=
  Real.exp (-(cost z / v)) / (2 * Real.pi * v)

def Feasible (v : ℝ) (f : ℂ → ℝ) : Prop :=
  (∀ᵐ z, 0 ≤ f z) ∧ Integrable f ∧ (∫ z, f z) = 1 ∧
  Integrable (fun z => cost z * f z) ∧ (∫ z, cost z * f z) = v ∧
  Integrable (fun z => f z • spatial z) ∧ (∫ z, f z • spatial z) = 0

open Classical in
noncomputable def entropy (f : ℂ → ℝ) : WithBot ℝ :=
  if Integrable (fun z => f z * Real.log (f z)) then
    ((-(∫ z, f z * Real.log (f z)) : ℝ) : WithBot ℝ) else ⊥

theorem main : ∀ v : ℝ, 0 < v →
    Feasible v (density v) ∧ entropy (density v) = ((1 + Real.log (2*Real.pi*v) : ℝ) : WithBot ℝ) ∧
    ∀ f : ℂ → ℝ, Feasible v f →
      Integrable (fun z => max (-(f z * Real.log (f z))) 0) ∧
      entropy f ≤ entropy (density v) ∧ (entropy f = entropy (density v) ↔ f =ᵐ[volume] density v) := by
  sorry

end OMA.S_mo_384371
