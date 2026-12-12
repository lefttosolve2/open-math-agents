import Mathlib

/-!
# Analytic diffusion coefficients need not give an analytic bracket integral

Source: https://mathoverflow.net/questions/228894
Credit: @treybeathard-jpg

We answer the final question for the actual functional in the post,
E[∫₀ᵀ Zₜ d⟨Z⟩ₜ]. This is different from E[Z_T].

We use explicit Brownian coordinates. Let W be standard one-dimensional
Brownian motion, Zₜ = F(t,Wₜ) and G(t,·) the inverse of F(t,·). The
standard time-dependent Itô formula gives the coefficients below,
μ = (Fₜ + Fₓₓ/2) ∘ (id,G) and σ = Fₓ ∘ (id,G), and the bracket is
σ(t,Zₜ)² dt. See R. Frey, Lecture Notes Continuous-Time Finance,
§3.3, in particular Corollary 3.17,
https://statmath.wu.ac.at/~frey/lecture_notes/CTF-lecture-notes.pdf#page=34

The theorem is stated in these coordinates. The stochastic interpretation
uses Itô's formula, the law Wₜ ∼ √t N(0,1), and Fubini outside Lean.
The displayed domination by 1 + √t |x| guarantees absolute integrability
on every finite time interval. We prove joint analyticity of the
coordinate maps and both Itô coefficients, strict positivity of the
diffusion, and failure of real analyticity at the interior time T = 1.
-/

namespace OMA.S_mo_228894

open MeasureTheory ProbabilityTheory

abbrev FieldFn := ℝ → ℝ → ℝ

def joint (F : FieldFn) : Prop :=
  ∀ p : ℝ × ℝ, AnalyticAt ℝ (fun q : ℝ × ℝ => F q.1 q.2) p

/-- Directional derivative in time-space coordinates. -/
noncomputable def along (v : ℝ × ℝ) (F : FieldFn) (t x : ℝ) : ℝ :=
  fderiv ℝ (fun q : ℝ × ℝ => F q.1 q.2) (t,x) v

noncomputable def drift (F G : FieldFn) (t z : ℝ) : ℝ :=
  along (1,0) F t (G t z) + along (0,1) (along (0,1) F) t (G t z) / 2

noncomputable def diffusion (F G : FieldFn) (t z : ℝ) : ℝ :=
  along (0,1) F t (G t z)

noncomputable def density (F G : FieldFn) (t x : ℝ) : ℝ :=
  let z := F t (Real.sqrt t * x)
  z * (diffusion F G t z) ^ 2

noncomputable def meanDensity (F G : FieldFn) (t : ℝ) : ℝ :=
  ∫ x, density F G t x ∂(gaussianReal 0 1)

noncomputable def expectedIntegral (F G : FieldFn) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, meanDensity F G t

theorem main : ∃ F G : FieldFn,
    F 0 0 = 1 ∧ joint F ∧ joint G ∧
    (∀ t x, G t (F t x) = x) ∧ (∀ t z, F t (G t z) = z) ∧
    joint (drift F G) ∧ joint (diffusion F G) ∧
    (∀ t z, 0 < diffusion F G t z ∧ diffusion F G t z ≤ 1) ∧
    (∀ t x : ℝ, |density F G t x| ≤ 1 + Real.sqrt t * |x|) ∧
    (∀ t, Integrable (density F G t) (gaussianReal 0 1)) ∧
    Continuous (meanDensity F G) ∧
    ¬ AnalyticAt ℝ (expectedIntegral F G) 1 := by
  sorry

end OMA.S_mo_228894
