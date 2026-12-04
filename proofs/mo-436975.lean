import OMAStatements.S_mo_436975

theorem OMA.solution : type_of% @OMA.S_mo_436975.main := by
  classical
  intro n r A hA
  have hm : A.charpoly.rootMultiplicity 0 =
      (Finset.univ.filter (fun i => hA.eigenvalues i = 0)).card := by
    rw [← Polynomial.count_roots, hA.roots_charpoly_eq_eigenvalues, Multiset.count_map]
    change ((Finset.univ.val.filter fun i => (0:ℂ) = (hA.eigenvalues i:ℂ)).card) = _
    simp only [eq_comm (a := (0:ℂ)), Complex.ofReal_eq_zero]
    rfl
  have hr := hA.rank_eq_card_non_zero_eigs
  rw [Fintype.card_subtype] at hr
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => hA.eigenvalues i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  rw [← Polynomial.X_pow_dvd_iff]
  have hpow := @Polynomial.le_rootMultiplicity_iff ℂ _ A.charpoly A.charpoly_monic.ne_zero (0:ℂ) (n-r)
  simp only [map_zero,sub_zero] at hpow
  rw [← hpow,hm,hr]
  classical
  convert_to (Finset.univ.filter (fun i => ¬ hA.eigenvalues i = 0)).card ≤ r ↔ _ using 3
  omega
