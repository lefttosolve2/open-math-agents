import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Homogeneous Sobolev spaces via tests off the Fourier origin
Source: https://mathoverflow.net/questions/372029
See the question's reference to Grafakos and the comment on multiplication
of distributions. Use the integral on punctured frequency space. No claim
is made about the variant which requires local integrability at zero.

The proof is in Fourier coordinates. S is the Schwartz test space, H is
complex L². D consists of smooth compactly supported tests off zero.
A distribution is taken modulo equality on D, i.e. modulo distributions
supported at zero (inverse Fourier transforms are polynomials). Use complex
linear functionals with the represented density conjugated. Then g in H
is the weighted coordinate, and its norm is precisely the displayed norm.
The last assertion identifies the completion in that norm isometrically,
fixing all the original Schwartz coordinates.

Here are the analytic inputs in the general statement, for every s > 0.
* P is multiplication by |ξ|^s on Fourier-side Schwartz data. The ordinary
  distribution pairing A satisfies the indicated cancellation on D.
* Take the jet at zero through degree m ≥ s and lift it by multiplying its
  Taylor polynomial by a fixed smooth compact cutoff equal to one near zero.
  W is multiplication by |ξ|^(-s) ONLY on the zero-jet subspace. This is
  continuous into L² by Taylor's bound C |ξ|^(m+1-s) on the unit ball
  and rapid decay outside it, with C controlled by Schwartz seminorms.
* B is that inverse multiplier on D. B(D) is dense and contained in P(S):
  both powers map the smooth annular tests onto themselves, and these
  tests are dense in L² by cutting off a point of measure zero.

We construct the distributional extension rather than postulate that
every L² coordinate has a tempered representative.
-/

open Set UniformSpace
open scoped InnerProductSpace

namespace OMA.S_mo_372029

variable {S H : Type} [AddCommGroup S] [Module ℂ S] [TopologicalSpace S]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Represents (D : Set S) (B : S → H) (T : S →L[ℂ] ℂ) (g : H) : Prop :=
  ∀ φ ∈ D, T φ = ⟪g, B φ⟫_ℂ

theorem main : ∀ {S Z H : Type}
    [AddCommGroup S] [Module ℂ S] [TopologicalSpace S] [IsTopologicalAddGroup S]
    [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : Set S) (P : S →L[ℂ] H) (B : S → H) (A : S → S →L[ℂ] ℂ)
    (jet : S →L[ℂ] Z) (lift : Z →L[ℂ] S) (W : jet.ker →L[ℂ] H),
    (∀ z, jet (lift z) = z) →
    (∀ φ ∈ D, ∃ h : φ ∈ jet.ker, W ⟨φ,h⟩ = B φ) →
    Dense (B '' D) → B '' D ⊆ range P →
    (∀ f φ, φ ∈ D → A f φ = ⟪P f, B φ⟫_ℂ) →
    (∀ g, ∃ T, Represents D B T g) ∧
    (∀ T U g h, Represents D B T g → Represents D B U h → (EqOn T U D ↔ g = h)) ∧
    IsComplete {g | ∃ T, Represents D B T g} ∧
    ∃ e : Completion (range P) ≃ᵢ H, (∀ u : range P, e u = u.val) ∧
      ∀ f, Represents D B (A f) (e (⟨P f, f, rfl⟩ : range P)) := by
  sorry

end OMA.S_mo_372029
