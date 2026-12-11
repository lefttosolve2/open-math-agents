import OMAStatements.S_mo_362060
import Mathlib

open OMA.S_mo_362060 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_362060.main := by
  intro n m v hm hmn
  have hF : (factors m v).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hFd : (factors m v).natDegree = m := by
    simp [factors]
  have hcpd : (criticalPart n m v).natDegree = m := by
    have hle : (criticalPart n m v).natDegree ≤ m := by
      refine natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hFd.le) (natDegree_mul_le.trans ?_)
      have := natDegree_derivative_le (factors m v)
      rw [natDegree_X]; omega
    refine natDegree_eq_of_le_of_coeff_ne_zero hle ?_
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have hc : (factors (j+1) v).coeff (j+1) = 1 := by simpa only [hFd] using hF.coeff_natDegree
    rw [criticalPart, coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative, hc]
    norm_cast
  have hcp0 : criticalPart n m v ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  refine ⟨monic_multiset_prod_of_monic _ _ fun w _ => monic_X_sub_C _, ?_, fun z hz => ?_⟩
  · simpa [criticalValues, IsAlgClosed.card_roots_eq_natDegree, hcpd] using
      natDegree_multiset_prod_X_sub_C_eq_card ((criticalPart n m v).roots.map (basePoly n m v).eval)
  · obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := ⟨n - m - 1, by omega⟩
    have hdP : derivative (basePoly n m v) = X ^ k * criticalPart n m v := by
      simp only [basePoly, criticalPart, hk, derivative_mul, derivative_X_pow, Nat.add_sub_cancel]; ring
    have hP0 : (basePoly n m v).eval 0 = 0 := by simp [basePoly, hk]
    simp [shiftedPoly, IsRoot, sub_eq_zero, hdP, criticalValues, eval_multiset_prod, Multiset.map_map,
      Multiset.prod_eq_zero_iff, mem_roots hcp0, -map_pow]
    refine ⟨fun H x h1 h2 => (H x h2.symm).2 h1, fun H w hw => ⟨fun h0 => ?_, fun h => H w h hw.symm⟩⟩
    exact absurd (by rw [← hw, h0, hP0]) (pow_ne_zero n hz)
