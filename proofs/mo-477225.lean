import OMAStatements.S_mo_477225
import Mathlib

/-!
On either chart the quadric restricted to the chart is `C (q 0) + X 1 * R` for an explicit
polynomial `R`, because both plane coordinates are multiples of `t = X 1`. Each of the three
ideal equalities then follows by exhibiting the generators of one side as explicit
combinations of the generators of the other side.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_477225.main := by
  intro k _ a q sc
  have hQ : ∃ R : MvPolynomial (Fin 4) k,
      OMA.S_mo_477225.quadOnChart q sc = C (q 0) + X 1 * R := by
    cases sc
    · refine ⟨C (q 1) + C (q 2) * X 0 + C (q 3) * X 1 + C (q 4) * X 1 * X 0 +
        C (q 5) * X 1 * X 0 ^ 2, ?_⟩
      show (C (q 0) + C (q 1) * X 1 + C (q 2) * (X 1 * X 0) + C (q 3) * (X 1) ^ 2 +
        C (q 4) * X 1 * (X 1 * X 0) + C (q 5) * (X 1 * X 0) ^ 2 : MvPolynomial (Fin 4) k) = _
      ring
    · refine ⟨C (q 1) * X 0 + C (q 2) + C (q 3) * X 1 * X 0 ^ 2 + C (q 4) * X 0 * X 1 +
        C (q 5) * X 1, ?_⟩
      show (C (q 0) + C (q 1) * (X 1 * X 0) + C (q 2) * X 1 + C (q 3) * (X 1 * X 0) ^ 2 +
        C (q 4) * (X 1 * X 0) * X 1 + C (q 5) * (X 1) ^ 2 : MvPolynomial (Fin 4) k) = _
      ring
  obtain ⟨R, hR⟩ := hQ
  have h0 : (C (0 : k) : MvPolynomial (Fin 4) k) = 0 := C_0
  unfold OMA.S_mo_477225.intersectionIdeal
  rw [hR]
  refine ⟨fun ha => ?_, fun ha hq => ?_, fun ha hq => ?_⟩
  · have h1 : (C a⁻¹ * C a : MvPolynomial (Fin 4) k) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ ha, C_1]
    have h2 : (C (q 0 / a) : MvPolynomial (Fin 4) k) = C a⁻¹ * C (q 0) := by
      rw [← C_mul, div_eq_inv_mul]
    rw [h2]
    apply le_antisymm
    · refine Ideal.span_le.2 (Set.insert_subset (Ideal.subset_span (Set.mem_insert _ _))
        (Set.singleton_subset_iff.2 ?_))
      refine Ideal.mem_span_pair.2 ⟨R * X 3, C a, ?_⟩
      linear_combination (C (q 0) * X 3) * h1
    · refine Ideal.span_le.2 (Set.insert_subset (Ideal.subset_span (Set.mem_insert _ _))
        (Set.singleton_subset_iff.2 ?_))
      refine Ideal.mem_span_pair.2 ⟨-(C a⁻¹ * R * X 3), C a⁻¹, ?_⟩
      linear_combination (X 2) * h1
  · subst ha
    have h1 : (C (q 0)⁻¹ * C (q 0) : MvPolynomial (Fin 4) k) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hq, C_1]
    apply le_antisymm
    · refine Ideal.span_le.2 (Set.insert_subset (Ideal.subset_span (Set.mem_insert _ _))
        (Set.singleton_subset_iff.2 ?_))
      refine Ideal.mem_span_pair.2 ⟨R * X 3, C (q 0), ?_⟩
      linear_combination (-(X 2 : MvPolynomial (Fin 4) k)) * h0
    · refine Ideal.span_le.2 (Set.insert_subset (Ideal.subset_span (Set.mem_insert _ _))
        (Set.singleton_subset_iff.2 ?_))
      refine Ideal.mem_span_pair.2 ⟨-(C (q 0)⁻¹ * R * X 3), C (q 0)⁻¹, ?_⟩
      linear_combination (C (q 0)⁻¹ * X 2) * h0 + (X 3) * h1
  · subst ha
    rw [hq]
    apply le_antisymm
    · refine Ideal.span_le.2 (Set.insert_subset (Ideal.mem_span_singleton_self _)
        (Set.singleton_subset_iff.2 ?_))
      refine Ideal.mem_span_singleton.2 ⟨R * X 3, ?_⟩
      linear_combination (X 2 + X 3 : MvPolynomial (Fin 4) k) * h0
    · exact Ideal.span_le.2 (Set.singleton_subset_iff.2
        (Ideal.subset_span (Set.mem_insert _ _)))
