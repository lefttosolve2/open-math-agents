import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

/-!
# Interior bootstrap in the JKO Fokker–Planck argument
Source: https://mathoverflow.net/questions/181603
See (55) of Jordan–Kinderlehrer–Otto as cited there and the discussion
of time derivatives at https://mathoverflow.net/a/434460.

Work in the distributions V on the open positive-time strip. D are
spatial derivatives, T the time derivative, M multiplication by smooth
time-independent coefficients K, d their derivatives, and bᵢ = ∂ᵢΨ.
Fix any 1 < p < ∞ for which the question has obtained ρ ∈ P = Lᵖ_loc.
This is an interior argument and does not infer regularity at time zero.

Here is precisely the potential estimate used as analytic input. If
(∂t-Δ)v = div f with v,f locally in Lᵖ then the spatial gradient of v
is locally in Lᵖ. Indeed cut off in space-time inside the strip.
The localized right side is the divergence of χf - 2v∇χ plus
v(∂tχ+Δχ) - ∇χ·f. Apply the heat potential estimates of
Ladyzhenskaya–Solonnikov–Ural'tseva cited in the question: the gradient
of the scalar potential and two spatial derivatives of the vector
potential are locally in Lᵖ. No derivatives of f are required here.

We derive all the higher estimates, including mixed time derivatives.
The final embedding input is ordinary local Sobolev embedding for all
orders in space-time. Smooth means having a smooth representative.
-/

namespace OMA.S_mo_181603

variable {V ι : Type} [AddCommGroup V] [Module ℝ V]

def Spatial (P : Submodule ℝ V) (D : ι → Module.End ℝ V) : ℕ → V → Prop
  | 0, u => u ∈ P
  | k + 1, u => u ∈ P ∧ ∀ i, Spatial P D k (D i u)

def Heat [Fintype ι] (D : ι → Module.End ℝ V) (T : Module.End ℝ V)
    (u : V) (f : ι → V) : Prop :=
  T u = ∑ i, D i (D i u + f i)

theorem main : ∀ {V ι K : Type} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (P : Submodule ℝ V) (D : ι → Module.End ℝ V) (T : Module.End ℝ V)
    (M : K → Module.End ℝ V) (d : ι → K → K) (b : ι → K) (Smooth : V → Prop),
    (∀ i j u, D i (D j u) = D j (D i u)) →
    (∀ i u, T (D i u) = D i (T u)) →
    (∀ a u, T (M a u) = M a (T u)) →
    (∀ i a u, D i (M a u) = M (d i a) u + M a (D i u)) →
    (∀ a, ∀ u ∈ P, M a u ∈ P) →
    (∀ v ∈ P, ∀ f, Heat D T v f → (∀ i, f i ∈ P) → ∀ i, D i v ∈ P) →
    (∀ v, (∀ j k : ℕ, Spatial P D k (T^[j] v)) → Smooth v) →
    ∀ ρ ∈ P, Heat D T ρ (fun i => M (b i) ρ) →
      (∀ j k : ℕ, Spatial P D k (T^[j] ρ)) ∧ Smooth ρ := by
  sorry

end OMA.S_mo_181603
