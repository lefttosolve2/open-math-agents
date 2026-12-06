import OMAStatements.S_mo_403787

theorem OMA.solution : type_of% @OMA.S_mo_403787.main := by
  intro m P Q h
  let J : MvPolynomial (Fin m) ℂ := MvPolynomial.C Complex.I
  have hJ : J^2 = -1 := by
    simp [J, ← map_pow, Complex.I_sq]
  have hp : (P+J*Q)*(P-J*Q) = 1 := by
    calc
      _ = P^2-J^2*Q^2 := by ring
      _ = P^2+Q^2 := by rw [hJ]; ring
      _ = 1 := h
  have hu : IsUnit (P+J*Q) := isUnit_iff_dvd_one.mpr ⟨P-J*Q,hp.symm⟩
  have hv : IsUnit (P-J*Q) := isUnit_iff_dvd_one.mpr ⟨P+J*Q,by simpa [mul_comm] using hp.symm⟩
  obtain ⟨u, _, hu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  obtain ⟨v, _, hv⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hv
  refine ⟨(u+v)/2, ?_⟩
  have hs : P+P = MvPolynomial.C (u+v) := by
    rw [map_add]
    linear_combination hu+hv
  have ht : (MvPolynomial.C ((u+v)/2) : MvPolynomial (Fin m) ℂ) + MvPolynomial.C ((u+v)/2) = MvPolynomial.C (u+v) := by
    rw [← map_add]
    congr 1
    ring
  apply mul_left_cancel₀ (show (2 : MvPolynomial (Fin m) ℂ) ≠ 0 by norm_num)
  linear_combination hs-ht