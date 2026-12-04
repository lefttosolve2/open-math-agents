import OMAStatements.S_mo_476756
import Mathlib

open OMA.S_mo_476756

theorem OMA.solution : type_of% @OMA.S_mo_476756.main := by
  intro K _ n S hcard hS hdet
  classical
  obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hQ : ∑ j, Polynomial.C (v j) * polynomial (S j) = 0 := by
    ext i
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
    simp only [Polynomial.coeff_C_mul]
    by_cases hi : i < n + 1
    · have h1 := congrFun hMv ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
      exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h1
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hdeg : (polynomial (S j)).natDegree ≤ n := by
        unfold polynomial
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ 1 fun a _ =>
          Polynomial.natDegree_X_sub_C_le a).trans ?_
        rw [hcard j]
        simp
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have hne : (Finset.univ.filter (fun j : Fin (n + 1) => v j ≠ 0)).Nonempty := by
    by_contra hemp
    apply hv0
    funext j
    by_contra hj
    exact hemp ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨j, hjmem, hjmax⟩ := Finset.exists_max_image _ id hne
  have hvj : v j ≠ 0 := (Finset.mem_filter.1 hjmem).2
  have hgt : ∀ i, j < i → v i = 0 := by
    intro i hji
    by_contra hi
    have h1 := hjmax i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
    exact absurd hji (not_lt.2 h1)
  have hpeval : ∀ (i : Fin (n + 1)) (a : K),
      (polynomial (S i)).eval a = ∏ b ∈ S i, (a - b) := by
    intro i a
    unfold polynomial
    rw [Polynomial.eval_prod]
    simp
  by_cases hj0 : j = 0
  · have hsum : ∑ i, Polynomial.C (v i) * polynomial (S i)
        = Polynomial.C (v j) * polynomial (S j) := by
      rw [Finset.sum_eq_single j]
      · intro i _ hij
        have hlt : j < i := by
          rw [hj0]
          exact Fin.pos_iff_ne_zero.2 (fun h => hij (h.trans hj0.symm))
        rw [hgt i hlt, map_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [hsum] at hQ
    have hp0 : polynomial (S j) ≠ 0 := by
      unfold polynomial
      exact Finset.prod_ne_zero_iff.2 fun a _ => Polynomial.X_sub_C_ne_zero a
    rcases mul_eq_zero.1 hQ with h | h
    · exact hvj (Polynomial.C_eq_zero.1 h)
    · exact hp0 h
  · obtain ⟨a, haS, hai⟩ := hS j hj0
    have h1 := congrArg (Polynomial.eval a) hQ
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero] at h1
    simp only [Polynomial.eval_mul, Polynomial.eval_C] at h1
    rw [Finset.sum_eq_single j] at h1
    · rw [hpeval] at h1
      rcases mul_eq_zero.1 h1 with h | h
      · exact hvj h
      · rw [Finset.prod_eq_zero_iff] at h
        obtain ⟨b, hb, hab⟩ := h
        exact haS (by rw [sub_eq_zero.1 hab]; exact hb)
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with hlt | hgt'
      · rw [hpeval, Finset.prod_eq_zero (hai i hlt) (sub_self a), mul_zero]
      · rw [hgt i hgt', zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j) h
