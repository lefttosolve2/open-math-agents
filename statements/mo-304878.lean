import Mathlib

/-!
# Ground energy comparisons on a cube

Source: https://mathoverflow.net/questions/304878

The boundary conditions are imposed on the form domains. The
Rayleigh quotient is taken over continuously differentiable
trial functions with the corresponding trace conditions.
Inclusion of the trial spaces gives the ordering. Comparison with
constant potentials gives the estimates on each cube. If the
potential has a limit at infinity, an interior and exterior
partition of unity gives a localization error of order R⁻².
A large trial bump near infinity bounds the Dirichlet energy
from above by the limiting potential up to a vanishing error.
-/

namespace OMA.S_mo_304878

open MeasureTheory Set Filter

abbrev Space (n : ℕ) := Fin n → ℝ

def cube (n : ℕ) (R : ℝ) : Set (Space n) :=
  Icc (fun _ => -R) (fun _ => R)

def dirichlet {n : ℕ} (R : ℝ) (u : Space n → ℝ) : Prop :=
  ∀ x ∈ cube n R, (∃ i, x i = -R ∨ x i = R) → u x = 0

def periodic {n : ℕ} (R : ℝ) (u : Space n → ℝ) : Prop :=
  ∀ x ∈ cube n R, ∀ i, x i = -R → u (Function.update x i R) = u x

noncomputable def energy {n : ℕ} (R : ℝ) (V : Space n → ℝ)
    (boundary : (Space n → ℝ) → Prop) : ℝ :=
  sInf {e : ℝ | ∃ u : Space n → ℝ,
    ContDiff ℝ 1 u ∧ boundary u ∧ (0 < ∫ x in cube n R, u x ^ 2) ∧
      e = (∫ x in cube n R,
        (∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2) + V x * u x ^ 2) /
        (∫ x in cube n R, u x ^ 2)}

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ V : Space n → ℝ, Continuous V →
      let neumannEnergy := fun R : ℝ => energy R V (fun _ => True)
      let periodicEnergy := fun R : ℝ => energy R V (periodic R)
      let dirichletEnergy := fun R : ℝ => energy R V (dirichlet R)
      (∀ R : ℝ, 0 < R → neumannEnergy R ≤ periodicEnergy R ∧ periodicEnergy R ≤ dirichletEnergy R) ∧
      (∀ (R a b : ℝ), 0 < R → (∀ x ∈ cube n R, a ≤ V x ∧ V x ≤ b) →
        periodicEnergy R - neumannEnergy R ≤ b - a ∧
        dirichletEnergy R - neumannEnergy R ≤ (n : ℝ) * (Real.pi / (2 * R)) ^ 2 + (b - a)) ∧
      (∀ L : ℝ, Tendsto V (cocompact (Space n)) (nhds L) →
        Tendsto (fun R => dirichletEnergy R - neumannEnergy R) atTop (nhds 0)) := by
  sorry

end OMA.S_mo_304878
