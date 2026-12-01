import OMAStatements.S_mo_284942

universe u

theorem OMA.solution : type_of% @OMA.S_mo_284942.main := by
  intro A _ h
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
  letI := hM
  let S := Localization.AtPrime M
  letI : IsJacobsonRing S := h M
  have hd : Disjoint (↑M.primeCompl : Set A) (↑P : Set A) := by
    rw [Set.disjoint_left]
    intro x hx hxP
    exact hx (hPM hxP)
  have hpS := IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl S P hP hd
  have he : Ideal.map (algebraMap A S) P = IsLocalRing.maximalIdeal S := by
    rw [← isJacobsonRing_iff_prime_eq.mp (inferInstance : IsJacobsonRing S) _ hpS]
    exact IsLocalRing.jacobson_eq_maximalIdeal _ hpS.ne_top
  have hEq : P = M := by
    rw [← IsLocalization.under_map_of_isPrime_disjoint M.primeCompl S hP hd, he]
    exact IsLocalization.AtPrime.under_maximalIdeal S M
  subst P
  exact Ideal.jacobson_eq_self_of_isMaximal
