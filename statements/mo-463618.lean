import Mathlib

/-!
# Beyond Watson's lemma

Source: https://mathoverflow.net/questions/463618
Credit: @treybeathard-jpg

The edited question asks how far generalized amplitudes can go. We give a
negative result for analytic functionals carried by the interval, and exact
representation in the unrestricted algebraic dual. The latter imposes no
continuity and does not yield a distributional representation.

The carrier condition on entire tests is the usual neighborhood sup-norm
estimate. The map is written on all functions for convenience, since any
linear functional on the subspace of entire tests has an algebraic extension.
Only its values on entire functions are constrained or used. In particular
this obstruction also applies to compactly supported distributions on the
interval via the Cauchy estimates for derivatives on the interval.
-/

open Filter Set Topology Asymptotics
open scoped ContDiff

namespace OMA.S_mo_463618

def Carried (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ U : Set ℂ, IsOpen U → (∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) ∈ U) →
    ∃ B : ℝ, 0 < B ∧ ∀ (g : ℂ → ℂ), Differentiable ℂ g →
      ∀ d : ℝ, 0 ≤ d → (∀ z ∈ U, ‖g z‖ ≤ d) → ‖T g‖ ≤ B * d

noncomputable def transform (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) (x : ℝ) : ℂ :=
  (x : ℂ)⁻¹ * T (fun z => Complex.exp (-z / (x : ℂ)))

theorem main :
    (∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧
      ∀ T : (ℂ → ℂ) →ₗ[ℂ] ℂ, Carried T →
      ∀ ε : ℝ, 0 < ε →
        ¬ ((fun x : ℝ => f x - transform T x) =O[𝓝[>] (0 : ℝ)]
          (fun x => Real.exp (-ε / x)))) ∧
    (∀ f : ℝ → ℂ, ∃ T : (Icc (0 : ℝ) 1 → ℂ) →ₗ[ℂ] ℂ,
      ∀ x : ℝ, 0 < x → (x : ℂ)⁻¹ * T (fun s => Complex.exp (-(s.val : ℂ) / (x : ℂ))) = f x) := by
  sorry

end OMA.S_mo_463618
