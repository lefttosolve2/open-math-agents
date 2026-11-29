import Mathlib

namespace OMA.S_mo_370461

open MeasureTheory

/-- An open set in R^2 has a C^1 boundary if near every boundary point, after a
linear isometry, the set is locally the epigraph of a C^1 function. -/
def HasC1Boundary (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ frontier Ω,
    ∃ (U : Set (EuclideanSpace ℝ (Fin 2)))
      (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (γ : ℝ → ℝ),
      IsOpen U ∧ p ∈ U ∧ ContDiff ℝ 1 γ ∧
      ∀ x ∈ U, x ∈ Ω ↔ γ ((L x) 0) < (L x) 1

/-- MathOverflow 370461: Let Ω₁, Ω₂ ⊆ ℝ² be open, connected, bounded, with
non-empty C¹ boundaries. Let f_n : cl(Ω₁) → cl(Ω₂) be C¹ bijective maps with
det(df_n) > 0, and suppose f_n converges to a C¹ function f : cl(Ω₁) → cl(Ω₂)
strongly in W^{1,2}. Must f be surjective? -/
theorem main :
    ∀ (Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))
      (_hΩ₁_open : IsOpen Ω₁) (_hΩ₂_open : IsOpen Ω₂)
      (_hΩ₁_conn : IsConnected Ω₁) (_hΩ₂_conn : IsConnected Ω₂)
      (_hΩ₁_bdd : Bornology.IsBounded Ω₁) (_hΩ₂_bdd : Bornology.IsBounded Ω₂)
      (_hΩ₁_bdry_ne : (frontier Ω₁).Nonempty) (_hΩ₂_bdry_ne : (frontier Ω₂).Nonempty)
      (_hΩ₁_c1 : HasC1Boundary Ω₁) (_hΩ₂_c1 : HasC1Boundary Ω₂)
      (f_n : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (_hfn_c1 : ∀ n, ContDiffOn ℝ 1 (f_n n) (closure Ω₁))
      (_hfn_bij : ∀ n, Set.BijOn (f_n n) (closure Ω₁) (closure Ω₂))
      (_hfn_det : ∀ n, ∀ x ∈ Ω₁, 0 < (fderiv ℝ (f_n n) x).det)
      (_hf_c1 : ContDiffOn ℝ 1 f (closure Ω₁))
      (_hf_maps : Set.MapsTo f (closure Ω₁) (closure Ω₂))
      (_hconv_L2 : Filter.Tendsto
        (fun n => ∫ x in Ω₁, ‖f_n n x - f x‖ ^ 2) Filter.atTop (nhds 0))
      (_hconv_grad : Filter.Tendsto
        (fun n => ∫ x in Ω₁, ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2) Filter.atTop (nhds 0)),
      Set.SurjOn f (closure Ω₁) (closure Ω₂) := by
  sorry

end OMA.S_mo_370461
