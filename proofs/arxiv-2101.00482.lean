import OMAStatements.S_arxiv_2101_00482

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_00482.main := by
  intro k ι _ _ w e F hF
  have h_euler : (∑ i : ι, w i • (X i * pderiv i F)) = e • F := by
    have hmono : ∀ d ∈ F.support,
        (∑ i : ι, w i • (X i * pderiv i (monomial d (coeff d F)))) =
          e • monomial d (coeff d F) := by
      intro d hd
      have hdeg : (∑ i : ι, w i * d i) = e := by
        have hw := hF (mem_support_iff.mp hd)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul, mul_comm] using hw
      have hterm : ∀ i : ι, X i * pderiv i (monomial d (coeff d F)) =
          d i • monomial d (coeff d F) := by
        intro i
        rw [pderiv_monomial]
        by_cases hdi : d i = 0
        · simp [hdi]
        · have hle : Finsupp.single i 1 ≤ d := by
            intro j
            by_cases hj : j = i
            · subst hj; simp [Nat.one_le_iff_ne_zero.mpr hdi]
            · simp [hj]
          rw [X, monomial_mul, one_mul, add_tsub_cancel_of_le hle, mul_comm, ← nsmul_eq_mul,
            smul_monomial]
      calc (∑ i : ι, w i • (X i * pderiv i (monomial d (coeff d F))))
          = ∑ i : ι, w i • (d i • monomial d (coeff d F)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hterm i]
        _ = (∑ i : ι, w i * d i) • monomial d (coeff d F) := by
            simp_rw [← mul_smul, Finset.sum_smul]
        _ = e • monomial d (coeff d F) := by rw [hdeg]
    conv_lhs =>
      arg 2; ext i
      rw [F.as_sum, map_sum, Finset.mul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    calc (∑ d ∈ F.support, ∑ i : ι, w i • (X i * pderiv i (monomial d (coeff d F))))
        = ∑ d ∈ F.support, e • monomial d (coeff d F) :=
          Finset.sum_congr rfl hmono
      _ = e • ∑ d ∈ F.support, monomial d (coeff d F) := Finset.smul_sum.symm
      _ = e • F := by rw [← F.as_sum]
  refine ⟨h_euler, fun he => ?_⟩
  let I := Ideal.span (Set.range fun i ↦ pderiv i F)
  have hF_mem : F ∈ I := by
    have hsum_mem : (∑ i : ι, w i • (X i * pderiv i F)) ∈ I := by
      refine Ideal.sum_mem I fun i _ => ?_
      rw [nsmul_eq_mul]
      exact Ideal.mul_mem_left I (w i : MvPolynomial ι k)
        (Ideal.mul_mem_left I (X i) (Ideal.subset_span ⟨i, rfl⟩))
    rw [h_euler, nsmul_eq_mul, ← map_natCast C e] at hsum_mem
    have hmul := Ideal.mul_mem_left I (C ((e : k)⁻¹)) hsum_mem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ he, map_one, one_mul] at hmul
  refine le_antisymm ?_ (Ideal.span_mono (Set.subset_insert _ _))
  rw [Ideal.span_le]
  rintro x (rfl | hx)
  · exact hF_mem
  · exact Ideal.subset_span hx
