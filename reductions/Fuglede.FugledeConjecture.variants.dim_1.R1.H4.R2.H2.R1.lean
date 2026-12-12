import OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R2
import Mathlib

/-!
Reduction of `Fuglede.FugledeConjecture.variants.dim_1.R1.H4.R2.H2` (non-rational-difference,
non-progression finite spectra `Γ` of size `p > 3` tiling families of integer subsets) by proving
unconditionally that `Γ.Nonempty` and `∀ S ∈ A, S.Nonempty` from `3 < p`, then splitting the
smallest open cardinality `p = 4` (`H1`) from `5 ≤ p` (`H2`).
-/

namespace OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R2_H2_R1

/-- Smallest remaining cardinality `p = 4` for irrational-difference non-progression spectra. -/
def H1 : Prop :=
  ∀ (Γ : Finset ℝ) (A : Finset (Finset ℤ)),
    Γ.card = 4 → Γ.Nonempty →
    (∀ S ∈ A, S.card = 4 ∧ S.Nonempty ∧ ∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ h →
      ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I * (g - h) * (k : ℝ)) = 0) →
    ¬ (∃ (α δ : ℝ) (f : Fin 4 ≃ Γ) (n : Fin 4 → ℤ),
      ∀ i, (f i).val = α + (i.val : ℝ) * δ + n i) →
    ¬ (∃ N : ℕ, 0 < N ∧ ∀ x ∈ Γ, ∀ y ∈ Γ, ∃ n : ℤ, (N : ℝ) * (x - y) = n) →
    (∃ T : Set ℤ, ∀ S ∈ A, ∀ m : ℤ,
      ∃! q : {k // k ∈ S} × {t // t ∈ T}, q.1.1 + q.2.1 = m)

/-- Higher cardinalities `5 ≤ p` for irrational-difference non-progression spectra. -/
def H2 : Prop :=
  ∀ (p : ℕ), 5 ≤ p → ∀ (Γ : Finset ℝ) (A : Finset (Finset ℤ)),
    Γ.card = p → Γ.Nonempty →
    (∀ S ∈ A, S.card = p ∧ S.Nonempty ∧ ∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ h →
      ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I * (g - h) * (k : ℝ)) = 0) →
    ¬ (∃ (α δ : ℝ) (f : Fin p ≃ Γ) (n : Fin p → ℤ),
      ∀ i, (f i).val = α + (i.val : ℝ) * δ + n i) →
    ¬ (∃ N : ℕ, 0 < N ∧ ∀ x ∈ Γ, ∀ y ∈ Γ, ∃ n : ℤ, (N : ℝ) * (x - y) = n) →
    (∃ T : Set ℤ, ∀ S ∈ A, ∀ m : ℤ,
      ∃! q : {k // k ∈ S} × {t // t ∈ T}, q.1.1 + q.2.1 = m)

theorem main : H1 → H2 →
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R2.H2 := by
  intro h1 h2 p hp Γ A hcard horth hgt3 hnoprog hnorat
  have hΓne : Γ.Nonempty := Finset.card_pos.mp (by omega)
  have horth' : ∀ S ∈ A, S.card = p ∧ S.Nonempty ∧ ∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ h →
      ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I * (g - h) * (k : ℝ)) = 0 := by
    intro S hS
    obtain ⟨hSc, hSo⟩ := horth S hS
    exact ⟨hSc, Finset.card_pos.mp (by omega), hSo⟩
  by_cases hp4 : p = 4
  · subst hp4
    exact h1 Γ A hcard hΓne horth' hnoprog hnorat
  · exact h2 p (by omega) Γ A hcard hΓne horth' hnoprog hnorat

end OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R2_H2_R1
