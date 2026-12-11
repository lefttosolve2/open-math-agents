import OMAStatements.S_mo_390369

open OMA.S_mo_390369

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_390369.main := by
  refine ⟨X ^ 3, 1, monic_X_pow 3, by simp, by simp [Nat.choose], ?_, ?_, ?_⟩
  · intro g _ _ hdeg s hs hgs
    have hg : g.natDegree = 2 := by
      rw [natDegree_X_pow] at hdeg
      omega
    by_cases h0 : s = 0
    · simp [h0]
    · have := natDegree_le_of_dvd hgs h0
      omega
  · refine ⟨X ^ 2, fun s hs hdvd => ?_⟩
    obtain ⟨q, hq⟩ := hdvd
    have h1 := congrArg (fun r : P => r.coeff 2) hq
    have hs2 : s.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [coeff_sub, coeff_X_pow, coeff_X_pow_mul', hs2] at h1
    simp at h1
  · intro p
    refine ⟨C (p.coeff 0), by simp, 3, ?_⟩
    exact pow_dvd_pow_of_dvd X_dvd_sub_C 3
