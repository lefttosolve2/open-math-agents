import OMAStatements.S_arxiv_2102_12383

open OMA.S_arxiv_2102_12383 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_12383.main := by
  intro F _ _ _ hF N P D hP hD
  have hleg (a : F) : legendre F a = quadraticChar F a := by
    have h := quadraticChar_card_sqrts hF a
    have he : {x : F | x ^ 2 = a}.toFinset = Finset.univ.filter (fun x : F => x ^ 2 = a) := by
      ext x
      simp
    rw [he] at h
    unfold legendre
    linarith
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (F := F) hF
  let E : (Fin N → F) ≃ (Fin N → F) :=
    { toFun := fun x i => (u : F) * x i
      invFun := fun x i => (↑u⁻¹ : F) * x i
      left_inv := fun x => funext fun i => by simp
      right_inv := fun x => funext fun i => by simp }
  have scaled (x : Fin N → F) :
      aeval (E x) P = (u : F) ^ D * aeval x P := by
    change eval₂ (algebraMap ℤ F) (E x) P = _ * eval₂ (algebraMap ℤ F) x P
    rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hd : m.degree = D := by
      rw [Finsupp.degree_eq_weight_one]
      exact hP (mem_support_iff.mp hm)
    simp only [E, Equiv.coe_fn_mk, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    change _ * ((u : F) ^ m.degree * _) = _
    rw [hd]
    ring
  have hchar (x : Fin N → F) :
      quadraticChar F (aeval (E x) P) = -quadraticChar F (aeval x P) := by
    rw [scaled, map_mul, map_pow, hu, hD.neg_one_pow, neg_one_mul]
  unfold legendreSum
  simp only [hleg]
  have hsum := E.sum_comp (fun x => quadraticChar F (aeval x P))
  simp_rw [hchar, Finset.sum_neg_distrib] at hsum
  linarith
