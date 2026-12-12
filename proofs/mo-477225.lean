import OMAStatements.S_mo_477225
import Mathlib
open OMA.S_mo_477225 MvPolynomial

theorem OMA.S_mo_477225.pair_le {R : Type*} [CommRing R] {a b : R} {I : Ideal R}
    (h1 : a ∈ I) (h2 : b ∈ I) : Ideal.span {a, b} ≤ I :=
  Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨h1, Set.singleton_subset_iff.mpr h2⟩)

/-- Every non-constant monomial of the quadric restricted to either chart contains t = X₁, so
Q = q₀ + X₁·R. Modulo X₁ the second generator becomes a·A + q₀·B; dividing by the unit a gives
A + (q₀/a)·B, for a = 0 and q₀ ≠ 0 it is a unit multiple of B, and for a = q₀ = 0 it lies in (X₁).
Each inclusion is witnessed by explicit coefficients in `Ideal.mem_span_pair`. -/
theorem OMA.solution : type_of% @OMA.S_mo_477225.main := by
  intro k _ a q sc
  have hQ : ∃ R, quadOnChart q sc = C (q 0) + X 1 * R := by
    cases sc
    · exact ⟨C (q 1) + C (q 2) * X 0 + C (q 3) * X 1 + C (q 4) * X 1 * X 0 +
        C (q 5) * X 1 * X 0 ^ 2, by simp [quadOnChart]; ring⟩
    · exact ⟨C (q 1) * X 0 + C (q 2) + C (q 3) * X 1 * X 0 ^ 2 + C (q 4) * X 0 * X 1 +
        C (q 5) * X 1, by simp [quadOnChart]; ring⟩
  obtain ⟨R, hR⟩ := hQ
  simp only [intersectionIdeal, hR]
  refine ⟨fun ha => ?_, fun ha hq => ?_, fun ha hq => ?_⟩
  · have h1 : (C a⁻¹ : ChartRing k) * C a = 1 := by rw [← C_mul, inv_mul_cancel₀ ha, C_1]
    have h2 : (C a⁻¹ : ChartRing k) * C (q 0) = C (q 0 / a) := by rw [← C_mul, div_eq_inv_mul]
    have h3 : (C a : ChartRing k) * C (q 0 / a) = C (q 0) := by
      rw [← C_mul, mul_div_cancel₀ _ ha]
    apply le_antisymm
    · apply OMA.S_mo_477225.pair_le
      · exact Ideal.mem_span_pair.mpr ⟨1, 0, by ring⟩
      · exact Ideal.mem_span_pair.mpr ⟨R * X 3, C a, by linear_combination X 3 * h3⟩
    · apply OMA.S_mo_477225.pair_le
      · exact Ideal.mem_span_pair.mpr ⟨1, 0, by ring⟩
      · exact Ideal.mem_span_pair.mpr ⟨-(C a⁻¹ * R * X 3), C a⁻¹, by
          linear_combination X 2 * h1 + X 3 * h2⟩
  · rw [ha, C_0]
    have h1 : (C (q 0)⁻¹ : ChartRing k) * C (q 0) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hq, C_1]
    apply le_antisymm
    · apply OMA.S_mo_477225.pair_le
      · exact Ideal.mem_span_pair.mpr ⟨1, 0, by ring⟩
      · exact Ideal.mem_span_pair.mpr ⟨R * X 3, C (q 0), by ring⟩
    · apply OMA.S_mo_477225.pair_le
      · exact Ideal.mem_span_pair.mpr ⟨1, 0, by ring⟩
      · exact Ideal.mem_span_pair.mpr ⟨-(C (q 0)⁻¹ * R * X 3), C (q 0)⁻¹, by
          linear_combination X 3 * h1⟩
  · rw [ha, hq, C_0]
    apply le_antisymm
    · apply OMA.S_mo_477225.pair_le
      · exact Ideal.subset_span (Set.mem_singleton _)
      · exact Ideal.mem_span_singleton'.mpr ⟨R * X 3, by ring⟩
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.subset_span (Set.mem_insert _ _)))
