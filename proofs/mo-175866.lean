import OMAStatements.S_mo_175866

open OMA.S_mo_175866 Matrix
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_175866.main := by
  intro d n P
  constructor
  · constructor
    · rintro ⟨l,hl⟩
      have hgram (i j : Fin d) : P i ⬝ᵥ P j = l i * l j := hl i j
      by_cases h : ∃ j, l j ≠ 0
      · obtain ⟨j, hj⟩ := h
        refine ⟨fun i => l i / l j, P j, ?_⟩
        intro i k
        let e := P i - (l i / l j) • P j
        have hh : e ⬝ᵥ e = 0 := by
          simp only [e, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          simp_rw [hgram]
          field_simp [hj]
          ring
        have he : e = 0 := dotProduct_self_eq_zero.mp hh
        exact congrFun (sub_eq_zero.mp he) k
      · push_neg at h
        refine ⟨0,0,?_⟩
        intro i k
        have hh : P i ⬝ᵥ P i = 0 := by rw [← covariance,hl,h,mul_zero]
        have he := congrFun (dotProduct_self_eq_zero.mp hh) k
        simpa using he
    · rintro ⟨a,u,hP⟩
      let S := u ⬝ᵥ u
      have hS : 0 ≤ S := by
        unfold S dotProduct
        exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      refine ⟨fun i => a i * Real.sqrt S, ?_⟩
      intro i j
      have hrow (i : Fin d) : P i = a i • u := funext (hP i)
      rw [covariance, hrow i, hrow j, smul_dotProduct, dotProduct_smul]
      change a i * (a j * S) = (a i * Real.sqrt S) * (a j * Real.sqrt S)
      nlinarith only [Real.sq_sqrt hS, show
        (a i * a j) * (Real.sqrt S)^2 = (a i*a j)*S by rw [Real.sq_sqrt hS]]
  · intro j hj ⟨l,hl⟩ i k
    have hd : Real.sqrt (covariance P j j) ≠ 0 := (Real.sqrt_pos.mpr hj).ne'
    have hs : Real.sqrt (covariance P j j) ^ 2 = l j * l j :=
      (Real.sq_sqrt hj.le).trans (hl j j)
    rw [div_mul_div_comm, ← pow_two, hs, hl i j, hl k j, hl i k]
    have hj' : l j * l j ≠ 0 := hs ▸ pow_ne_zero 2 hd
    apply (eq_div_iff hj').mpr
    ring
