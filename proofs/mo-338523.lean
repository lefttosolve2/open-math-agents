import OMAStatements.S_mo_338523

theorem OMA.solution : type_of% @OMA.S_mo_338523.main := by
  rintro ⟨φ, hφ⟩
  obtain ⟨x, hx⟩ := φ.surjective 1
  have heq : ((x : ℚ) - 1) ^ 3 / (x : ℚ) = 1 := by
    rw [← hφ x, hx]
  have hxpos : (0 : ℚ) < (x : ℚ) := x.prop
  have hq : ((x : ℚ) - 1) ^ 3 = (x : ℚ) := by
    rwa [div_eq_one_iff_eq hxpos.ne'] at heq
  set q : ℚ := (x : ℚ)
  set a : ℤ := q.num
  set b : ℕ := q.den
  have hbpos : 0 < b := q.pos
  have hqb : q = (a : ℚ) / (b : ℚ) := (Rat.num_div_den q).symm
  have hbne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hbpos.ne'
  have hq_eq : ((a : ℚ) - (b : ℚ)) ^ 3 = (a : ℚ) * (b : ℚ) ^ 2 := by
    rw [hqb] at hq
    field_simp [hbne] at hq
    linarith
  have hint : (a - (b : ℤ)) ^ 3 = a * (b : ℤ) ^ 2 := by
    exact_mod_cast hq_eq
  have ha_dvd : a ∣ (b : ℤ) ^ 3 := by
    refine ⟨a ^ 2 - 3 * a * (b : ℤ) + 2 * (b : ℤ) ^ 2, ?_⟩
    linarith
  have hb_dvd : (b : ℤ) ∣ a ^ 3 := by
    refine ⟨3 * a ^ 2 - 2 * a * (b : ℤ) + (b : ℤ) ^ 2, ?_⟩
    linarith
  have hcop : Nat.Coprime a.natAbs b := q.reduced
  have ha_nat_dvd : a.natAbs ∣ b ^ 3 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr ha_dvd
    simpa [Int.natAbs_pow] using h1
  have hb_nat_dvd : b ∣ a.natAbs ^ 3 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hb_dvd
    simpa [Int.natAbs_pow] using h1
  have ha1 : a.natAbs = 1 := by
    have hcp : Nat.Coprime a.natAbs (b ^ 3) := hcop.pow_right 3
    exact Nat.dvd_one.mp (hcp.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl ha_nat_dvd)
  have hb1 : b = 1 := by
    have hcp : Nat.Coprime b (a.natAbs ^ 3) := hcop.symm.pow_right 3
    exact Nat.dvd_one.mp (hcp.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hb_nat_dvd)
  rcases Int.natAbs_eq_iff.mp ha1 with ha | ha <;> simp [ha, hb1] at hint
