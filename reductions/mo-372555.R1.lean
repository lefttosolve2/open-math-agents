import OMAStatements.S_mo_372555

-- Reduction mo-372555.R1 of On strong resolvent convergence of unbounded operators
-- Credit: @experimental-penguin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_372555_R1

open MeasureTheory Filter

/-- The analytic setup: a positive potential `V` blowing up at infinity, a dense domain `D`,
the multiplication operator `M_V`, and a sequence of symmetric unbounded operators `Δ N`
with resolvents `R N = (Δ N - i)⁻¹` and `R_neg N = (Δ N + i)⁻¹` such that
`R N φ → i • φ` strongly for every `φ`. -/
def H1 : Prop :=
  ∃ (V : ℝ → ℝ) (D : Submodule ℂ OMA.S_mo_372555.H) (M_V : D →ₗ[ℂ] OMA.S_mo_372555.H)
    (Δ : ℕ → D →ₗ[ℂ] OMA.S_mo_372555.H) (R R_neg : ℕ → OMA.S_mo_372555.H →L[ℂ] OMA.S_mo_372555.H),
    Continuous V ∧
    (∀ x : ℝ, 0 < V x) ∧
    Tendsto V (cocompact ℝ) atTop ∧
    LocallyIntegrable (fun x : ℝ => (V x) ^ 2) volume ∧
    Dense (D : Set OMA.S_mo_372555.H) ∧
    (∀ φ : OMA.S_mo_372555.H, φ ∈ D → MemLp (fun x : ℝ => (V x : ℂ) * φ x) 2 volume) ∧
    (∀ φ : D, (M_V φ : ℝ → ℂ) =ᵐ[volume] fun x : ℝ => (V x : ℂ) * (φ : OMA.S_mo_372555.H) x) ∧
    (∀ N : ℕ, ∀ C : ℝ, ∃ φ : D, C * ‖(φ : OMA.S_mo_372555.H)‖ < ‖Δ N φ‖) ∧
    (∀ N : ℕ, ∀ φ ψ : D, inner ℂ (Δ N φ) (ψ : OMA.S_mo_372555.H) = inner ℂ (φ : OMA.S_mo_372555.H) (Δ N ψ)) ∧
    (∀ N : ℕ, ∀ φ : OMA.S_mo_372555.H, ∃ h : R N φ ∈ D, Δ N ⟨R N φ, h⟩ - Complex.I • R N φ = φ) ∧
    (∀ N : ℕ, ∀ φ : D, R N (Δ N φ - Complex.I • (φ : OMA.S_mo_372555.H)) = (φ : OMA.S_mo_372555.H)) ∧
    (∀ N : ℕ, ∀ φ : OMA.S_mo_372555.H, ∃ h : R_neg N φ ∈ D, Δ N ⟨R_neg N φ, h⟩ + Complex.I • R_neg N φ = φ) ∧
    (∀ N : ℕ, ∀ φ : D, R_neg N (Δ N φ + Complex.I • (φ : OMA.S_mo_372555.H)) = (φ : OMA.S_mo_372555.H)) ∧
    (∀ φ : OMA.S_mo_372555.H, Tendsto (fun N : ℕ => R N φ) atTop (nhds (Complex.I • φ)))

/-- Given the analytic setup, the perturbed resolvents `T N = (Id + M_V ∘ R N)⁻¹` exist as
bounded two-sided inverses, yet strong convergence to the expected limit
`T_lim = (i (V - i))⁻¹` fails for some `ψ`. -/
def H2 : Prop :=
  ∀ (V : ℝ → ℝ) (D : Submodule ℂ OMA.S_mo_372555.H) (M_V : D →ₗ[ℂ] OMA.S_mo_372555.H)
    (Δ : ℕ → D →ₗ[ℂ] OMA.S_mo_372555.H) (R R_neg : ℕ → OMA.S_mo_372555.H →L[ℂ] OMA.S_mo_372555.H),
    Continuous V →
    (∀ x : ℝ, 0 < V x) →
    Tendsto V (cocompact ℝ) atTop →
    LocallyIntegrable (fun x : ℝ => (V x) ^ 2) volume →
    Dense (D : Set OMA.S_mo_372555.H) →
    (∀ φ : OMA.S_mo_372555.H, φ ∈ D → MemLp (fun x : ℝ => (V x : ℂ) * φ x) 2 volume) →
    (∀ φ : D, (M_V φ : ℝ → ℂ) =ᵐ[volume] fun x : ℝ => (V x : ℂ) * (φ : OMA.S_mo_372555.H) x) →
    (∀ N : ℕ, ∀ C : ℝ, ∃ φ : D, C * ‖(φ : OMA.S_mo_372555.H)‖ < ‖Δ N φ‖) →
    (∀ N : ℕ, ∀ φ ψ : D, inner ℂ (Δ N φ) (ψ : OMA.S_mo_372555.H) = inner ℂ (φ : OMA.S_mo_372555.H) (Δ N ψ)) →
    (∀ N : ℕ, ∀ φ : OMA.S_mo_372555.H, ∃ h : R N φ ∈ D, Δ N ⟨R N φ, h⟩ - Complex.I • R N φ = φ) →
    (∀ N : ℕ, ∀ φ : D, R N (Δ N φ - Complex.I • (φ : OMA.S_mo_372555.H)) = (φ : OMA.S_mo_372555.H)) →
    (∀ N : ℕ, ∀ φ : OMA.S_mo_372555.H, ∃ h : R_neg N φ ∈ D, Δ N ⟨R_neg N φ, h⟩ + Complex.I • R_neg N φ = φ) →
    (∀ N : ℕ, ∀ φ : D, R_neg N (Δ N φ + Complex.I • (φ : OMA.S_mo_372555.H)) = (φ : OMA.S_mo_372555.H)) →
    (∀ φ : OMA.S_mo_372555.H, Tendsto (fun N : ℕ => R N φ) atTop (nhds (Complex.I • φ))) →
    ∃ (T : ℕ → OMA.S_mo_372555.H →L[ℂ] OMA.S_mo_372555.H) (T_lim : OMA.S_mo_372555.H →L[ℂ] OMA.S_mo_372555.H),
      (∀ φ : OMA.S_mo_372555.H, (T_lim φ : ℝ → ℂ) =ᵐ[volume]
        fun x : ℝ => (Complex.I * ((V x : ℂ) - Complex.I))⁻¹ * φ x) ∧
      (∀ N : ℕ, ∀ φ : OMA.S_mo_372555.H, ∃ h : R N (T N φ) ∈ D, T N φ + M_V ⟨R N (T N φ), h⟩ = φ) ∧
      (∀ N : ℕ, ∀ φ : OMA.S_mo_372555.H, ∃ h : R N φ ∈ D, T N (φ + M_V ⟨R N φ, h⟩) = φ) ∧
      (∃ ψ : OMA.S_mo_372555.H, ¬ Tendsto (fun N : ℕ => T N ψ) atTop (nhds (T_lim ψ)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_372555.main := by
  intro h1 h2
  rcases h1 with ⟨V, D, M_V, Δ, R, R_neg, hV, hpos, hcocomp, hloc, hdense, hmem, hMV, hunb,
    hsym, hres, hres2, hresneg, hresneg2, hconv⟩
  rcases h2 V D M_V Δ R R_neg hV hpos hcocomp hloc hdense hmem hMV hunb hsym hres hres2
    hresneg hresneg2 hconv with ⟨T, T_lim, hTlim, hT1, hT2, hfail⟩
  exact ⟨V, D, M_V, Δ, R, R_neg, T, T_lim, hV, hpos, hcocomp, hloc, hdense, hmem, hMV, hTlim,
    hunb, hsym, hres, hres2, hresneg, hresneg2, hconv, hT1, hT2, hfail⟩

end OMA.R_mo_372555_R1
