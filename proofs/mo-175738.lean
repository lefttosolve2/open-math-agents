import OMAStatements.S_mo_175738

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro G _ a₁ a₂ k₁ k₂ hlt h₁ h₂ _ hgen H hH
  obtain ⟨φ, hφ⟩ := hH
  let m := 2 ^ (k₁ - 1)
  have hm : 0 < m := by dsimp [m]; positivity
  have horder : orderOf a₁ = m * 2 := by
    rw [h₁]
    dsimp [m]
    rw [← pow_succ]
    congr 1
    omega
  have hsquare : (a₁ ^ m) ^ 2 = 1 := by
    rw [← pow_mul, ← horder, pow_orderOf_eq_one]
  have hnontrivial : a₁ ^ m ≠ 1 := by
    intro heq
    have hdvd := orderOf_dvd_of_pow_eq_one heq
    rw [horder] at hdvd
    have hle := Nat.le_of_dvd hm hdvd
    omega
  have hkill : a₂ ^ m = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [h₂]
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨i, j, hij⟩ := hgen (φ a₁)
  have himage : φ (a₁ ^ m) = (a₁ ^ m) ^ i := by
    rw [map_pow, hij, mul_pow, pow_right_comm a₁, pow_right_comm a₂, hkill,
      one_pow, mul_one]
  apply (hφ _).2
  rcases Nat.even_or_odd i with hi | hi
  · obtain ⟨t, ht⟩ := hi
    have heven : i = 2 * t := by omega
    rw [heven, pow_mul, hsquare, one_pow] at himage
    exact (hnontrivial (φ.injective (himage.trans φ.map_one.symm))).elim
  · obtain ⟨t, ht⟩ := hi
    rw [himage, ht, pow_add, pow_mul, hsquare, one_pow, one_mul, pow_one]
