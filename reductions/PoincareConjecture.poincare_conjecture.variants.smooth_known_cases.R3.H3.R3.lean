import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3

/-! Angular classification by finite products of sphere maps whose Jacobians have no
nonpositive real eigenvalue. The interpolation and covering argument works in all dimensions. -/

-- Reduction PoincareConjecture.poincare_conjecture.variants.smooth_known_cases.R3.H3.R3 of step PoincareConjecture.poincare_conjecture.variants.smooth_known_cases.R3.H3
-- Credit: @para1lel

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R3

open Set
open scoped ContDiff

/-- Finite spectral factorization of angular twists in the four classification dimensions. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({6,12,56,61} : Set ℕ) →
    let E := EuclideanSpace ℝ (Fin n)
    ∀ t : E ≃ₜ E, (∀ r : ℝ, 0 ≤ r → ∀ x, t (r • x) = r • t x) →
      (∀ x, ‖t x‖ = ‖x‖) →
      (∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ t u ∧ ContDiffAt ℝ ∞ t.symm u) →
      (¬∃ B : E ≃L[ℝ] E, ∀ u, ‖u‖ = 1 → t u = ‖B u‖⁻¹ • B u) →
      t.toEquiv ∈ Subgroup.closure {e : Equiv.Perm E |
        (∃ a : E ≃ₗᵢ[ℝ] E, e = a.toEquiv) ∨
        ((∀ r : ℝ, 0 ≤ r → ∀ x, e (r • x) = r • e x) ∧ (∀ x, ‖e x‖ = ‖x‖) ∧
         (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ e x) ∧ Continuous e ∧
         ∀ u, ‖u‖ = 1 → ∀ a : ℝ, a ≤ 0 → ∀ v, fderiv ℝ e u v = a • v → v = 0)}

/-- Products of spectrally admissible twists and isometries admit smooth angular isotopies. -/
def H2 : Prop :=
  ∀ n : ℕ, let E := EuclideanSpace ℝ (Fin n)
    ∀ t : Equiv.Perm E, t ∈ Subgroup.closure {e : Equiv.Perm E |
      (∃ a : E ≃ₗᵢ[ℝ] E, e = a.toEquiv) ∨
      ((∀ r : ℝ, 0 ≤ r → ∀ x, e (r • x) = r • e x) ∧ (∀ x, ‖e x‖ = ‖x‖) ∧
       (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ e x) ∧ Continuous e ∧
       ∀ u, ‖u‖ = 1 → ∀ a : ℝ, a ≤ 0 → ∀ v, fderiv ℝ e u v = a • v → v = 0)} →
      ∃ (a : E ≃ₗᵢ[ℝ] E) (A : ℝ → E ≃ E),
        (∀ s (r : ℝ), 0 ≤ r → ∀ x, A s (r • x) = r • A s x) ∧
        (∀ s ∈ Icc (0:ℝ) 1, ∀ u, ‖u‖ = 1 → ‖A s u‖ = 1) ∧
        (∀ u, ‖u‖ = 1 → A 0 u = a u ∧ A 1 u = t u) ∧
        (∀ s ∈ Icc (0:ℝ) 1, ∀ u, ‖u‖ = 1 →
          ContDiffAt ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (s,u) ∧
          ContDiffAt ℝ ∞ (fun z : ℝ × E => (A z.1).symm z.2) (s,u))

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3.H3 := by
  intro factor deform n hn E t hh hnorm hs hnonlinear
  exact deform n t.toEquiv (factor n hn t hh hnorm hs hnonlinear)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R3
