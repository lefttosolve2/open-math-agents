import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Analysis.Complex.Basic

/-!
# An isometric dual and predual description for A¹ on any plane domain
Source: https://mathoverflow.net/questions/132441

There is a quotient description independent of connectivity. With the
complex bilinear integral pairing, the dual is L∞ modulo the annihilator
of A¹, with the quotient norm attained. A predual is C₀ modulo the
uniform closure of the ∂bar derivatives of smooth compactly supported
functions. This gives concrete spaces without a conformal chart or
regular boundary, though it does not identify a Bloch norm.

Use E = L¹(Ω), P = A¹(Ω), G = C₀(Ω). View E* as L∞ by L¹ duality
and G* as finite complex measures by Riesz–Markov. J embeds a density
as a measure isometrically. tests are the indicated ∂bar derivatives.
The analytic inputs are the distributional Cauchy–Riemann test for
holomorphic densities and Weyl's lemma: a finite measure annihilating
the tests has a smooth density (its distributional Laplacian vanishes).
The density is integrable since its total variation is finite.

The first two conclusions describe restriction, optimal extensions and
the equivalence relation on representatives. The last two establish the
predual isometry in both directions by evaluation on quotient classes.
-/

namespace OMA.S_mo_132441

theorem main : ∀ {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (P : Submodule ℂ E)
    (J : E →ₗᵢ[ℂ] (G →L[ℂ] ℂ)) (tests : Set G),
    (∀ x, x ∈ P ↔ ∀ v ∈ tests, J x v = 0) →
    (∀ μ : G →L[ℂ] ℂ, (∀ v ∈ tests, μ v = 0) → ∃ x, J x = μ) →
    let N := (Submodule.span ℂ tests).topologicalClosure
    (∀ L : P →L[ℂ] ℂ, ∃ F : E →L[ℂ] ℂ, (∀ x : P, F x = L x) ∧ ‖F‖ = ‖L‖ ∧
      ∀ F' : E →L[ℂ] ℂ, (∀ x : P, F' x = L x) → ‖F‖ ≤ ‖F'‖) ∧
    (∀ F F' : E →L[ℂ] ℂ, (∀ x : P, F x = F' x) ↔ ∀ x ∈ P, (F-F') x = 0) ∧
    (∀ x : P, ∃! L : (G ⧸ N) →L[ℂ] ℂ, (∀ v, L (N.mkQ v) = J x v) ∧ ‖L‖ = ‖x‖) ∧
    (∀ L : (G ⧸ N) →L[ℂ] ℂ, ∃! x : P, (∀ v, L (N.mkQ v) = J x v) ∧ ‖L‖ = ‖x‖) := by
  sorry

end OMA.S_mo_132441
