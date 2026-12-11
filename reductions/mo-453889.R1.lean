import OMAStatements.S_mo_453889

namespace OMA.R_mo_453889_R1

open MeasureTheory Set

/-- Existence at the unit eigenvalue. -/
def H1 : Prop :=
  ∃ f : ℝ → ℝ,
    ContinuousOn f (Ioi 0) ∧ IntegrableOn f (Ioi 0) ∧
    (∃ x > 0, f x ≠ 0) ∧
    ∀ x > 0, f x = (2 * Real.pi)⁻¹ * ∫ y in Ioi (0 : ℝ), f y / (x ^ 2 + y ^ 2)

/-- Positive dilations multiply the eigenvalue. Nonzero real eigenfunctions at positive
eigenvalues also take both signs. -/
def H2 : Prop :=
  (∀ (c lam : ℝ), 0 < c → ∀ f : ℝ → ℝ,
    ContinuousOn f (Ioi 0) → IntegrableOn f (Ioi 0) → (∃ x > 0, f x ≠ 0) →
    (∀ x > 0, lam * f x = (2 * Real.pi)⁻¹ * ∫ y in Ioi (0 : ℝ), f y / (x ^ 2 + y ^ 2)) →
    ContinuousOn (fun x => f (c * x)) (Ioi 0) ∧ IntegrableOn (fun x => f (c * x)) (Ioi 0) ∧
    (∃ x > 0, f (c * x) ≠ 0) ∧
    ∀ x > 0, (c * lam) * f (c * x) =
      (2 * Real.pi)⁻¹ * ∫ y in Ioi (0 : ℝ), f (c * y) / (x ^ 2 + y ^ 2)) ∧
  (∀ (lam : ℝ), 0 < lam → ∀ f : ℝ → ℝ,
    ContinuousOn f (Ioi 0) → IntegrableOn f (Ioi 0) → (∃ x > 0, f x ≠ 0) →
    (∀ x > 0, lam * f x = (2 * Real.pi)⁻¹ * ∫ y in Ioi (0 : ℝ), f y / (x ^ 2 + y ^ 2)) →
    (∃ x > 0, 0 < f x) ∧ (∃ x > 0, f x < 0))

theorem main : H1 → H2 → type_of% @OMA.S_mo_453889.main := by
  rintro ⟨f, hc, hi, hn, hf⟩ ⟨hscale, _⟩ lam hlam
  have hunit (x : ℝ) (hx : 0 < x) :
      (1 : ℝ) * f x = (2 * Real.pi)⁻¹ * ∫ y in Ioi (0 : ℝ), f y / (x ^ 2 + y ^ 2) := by
    simpa only [one_mul] using hf x hx
  refine ⟨fun x => f (lam * x), ?_⟩
  simpa only [mul_one] using hscale lam 1 hlam f hc hi hn hunit

end OMA.R_mo_453889_R1
