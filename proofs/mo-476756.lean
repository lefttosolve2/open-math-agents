import OMAStatements.S_mo_476756

theorem OMA.solution : type_of% @OMA.S_mo_476756.main := by
  open OMA.S_mo_476756 Matrix Polynomial Finset in
  classical
  intro K _ n S hCard hOrd hDet
  obtain ⟨v,hv,hM⟩ := exists_mulVec_eq_zero_iff.mpr hDet
  let p (j : Fin (n+1)) := polynomial (S j)
  have hDegree (j : Fin (n+1)) : (p j).natDegree = n := by
    simp [p,polynomial,natDegree_prod_of_monic,monic_X_sub_C,hCard j]
  have hPoly : (∑ j, C (v j) * p j) = 0 := by
    ext k
    rw [finsetSum_coeff,coeff_zero]
    simp only [coeff_C_mul]
    by_cases hk : k < n+1
    · simpa [mulVec,dotProduct,p,mul_comm] using
        congrArg (fun x : Fin (n+1) → K => x ⟨k,hk⟩) hM
    · have hk' : n < k := by omega
      exact sum_eq_zero fun j _ => by rw [coeff_eq_zero_of_natDegree_lt (hDegree j ▸ hk'),mul_zero]
  let T := univ.filter (fun j => v j ≠ 0)
  have hT : T.Nonempty := by
    by_contra hn
    apply hv
    funext j
    by_contra hj
    exact hn ⟨j,mem_filter.2 ⟨mem_univ _,hj⟩⟩
  obtain ⟨j,hj,hMax⟩ := T.exists_max_image id hT
  have hjv : v j ≠ 0 := (mem_filter.mp hj).2
  have hsv (i) (hi : j < i) : v i = 0 := by
    by_contra hn
    exact (not_le_of_gt hi) (hMax i (mem_filter.2 ⟨mem_univ _,hn⟩))
  by_cases hj₀ : j = 0
  · have hS : (∑ i, C (v i) * p i) = C (v j) * p j := by
      apply sum_eq_single j
      · intro i _ hi
        rw [hsv i (by rw [hj₀]; exact Fin.pos_iff_ne_zero.mpr (hj₀ ▸ hi)),map_zero,zero_mul]
      · simp
    have hm : (p j).Monic := monic_prod_X_sub_C id (S j)
    exact (mul_ne_zero (by simpa using hjv) hm.ne_zero) (hS ▸ hPoly)
  · obtain ⟨a,ha,hprev⟩ := hOrd j hj₀
    have ha₀ : (p j).eval a ≠ 0 := by
      simp only [p,polynomial,eval_prod,eval_sub,eval_X,eval_C]
      apply prod_ne_zero_iff.2
      intro b hb he
      exact ha ((sub_eq_zero.mp he) ▸ hb)
    have he : (∑ i, v i * (p i).eval a) = 0 := by
      simpa [eval_finsetSum] using congrArg (eval a) hPoly
    have hS : (∑ i, v i * (p i).eval a) = v j * (p j).eval a := by
      apply sum_eq_single j
      · intro i _ hne
        rcases lt_or_gt_of_ne hne with hi|hi
        · have hZero : (p i).eval a = 0 := by
            simp only [p,polynomial,eval_prod,eval_sub,eval_X,eval_C]
            exact prod_eq_zero (hprev i hi) (sub_self a)
          rw [hZero,mul_zero]
        · rw [hsv i hi,zero_mul]
      · simp
    exact (mul_ne_zero hjv ha₀) (hS ▸ he)
