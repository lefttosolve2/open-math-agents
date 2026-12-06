import OMAStatements.S_mo_358583

theorem OMA.solution : type_of% @OMA.S_mo_358583.main := by
  intro p hp h5
  have hndvd2 : ¬ 2 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega
  have hndvd3 : ¬ 3 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h3 <;> omega
  let q := p / 24
  let r := p % 24
  have hp_eq : p = 24 * q + r := by dsimp [q, r]; omega
  have hr_lt : r < 24 := Nat.mod_lt p (by norm_num)
  have hr_mod2 : r % 2 = 1 := by
    have : p % 2 ≠ 0 := fun h => hndvd2 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hr_mod3 : r % 3 ≠ 0 := by
    have : p % 3 ≠ 0 := fun h => hndvd3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hr_ge1 : 1 ≤ r := by omega
  have hr2_mod : (r ^ 2 - 1) % 24 = 0 := by
    have hcases : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 := by omega
    rcases hcases with h | h | h | h | h | h | h | h <;> simp [h]
  have hr2_ge1 : 1 ≤ r ^ 2 := by nlinarith
  have hdiv : 24 * ((r ^ 2 - 1) / 24) = r ^ 2 - 1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hr2_mod)
  have hx_eq : (p ^ 2 - 1) / 24 - p * (p / 24) = q * r + (r ^ 2 - 1) / 24 := by
    have hnum : p ^ 2 - 1 = 24 * (24 * q ^ 2 + 2 * q * r + (r ^ 2 - 1) / 24) := by
      have hp_sq : p ^ 2 = 24 * (24 * q ^ 2 + 2 * q * r) + r ^ 2 := by rw [hp_eq]; ring
      calc p ^ 2 - 1 = 24 * (24 * q ^ 2 + 2 * q * r) + (r ^ 2 - 1) := by omega
        _ = 24 * (24 * q ^ 2 + 2 * q * r) + 24 * ((r ^ 2 - 1) / 24) := by rw [hdiv]
        _ = 24 * (24 * q ^ 2 + 2 * q * r + (r ^ 2 - 1) / 24) := by ring
    rw [hnum, Nat.mul_div_right _ (by norm_num)]
    have hprod : p * (p / 24) = 24 * q ^ 2 + q * r := by
      change p * q = 24 * q ^ 2 + q * r
      rw [hp_eq]; ring
    have hmul2 : 2 * q * r = q * r + q * r := by ring
    rw [hprod, hmul2]
    omega
  dsimp only
  rw [hx_eq]
  have hr_div_lt : (r ^ 2 - 1) / 24 < r := by
    have h1 : r ^ 2 < 24 * r + 1 := by nlinarith
    exact Nat.div_lt_of_lt_mul (by omega)
  have hlow : 1 ≤ q * r + (r ^ 2 - 1) / 24 := by
    by_cases hq0 : q = 0
    · have hr5 : 5 ≤ r := by omega
      have hsq25 : 25 ≤ r ^ 2 := by nlinarith
      have h1 : 24 ≤ r ^ 2 - 1 := by omega
      have h2 : 1 ≤ (r ^ 2 - 1) / 24 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
      omega
    · have : 1 ≤ q * r := by nlinarith [Nat.pos_of_ne_zero hq0]
      omega
  have hhigh : q * r + (r ^ 2 - 1) / 24 ≤ p - 1 := by
    have hqr : q * r ≤ 23 * q := by nlinarith
    omega
  have hmul_eq : 24 * (q * r + (r ^ 2 - 1) / 24) + 1 = p * r := by
    calc 24 * (q * r + (r ^ 2 - 1) / 24) + 1
      _ = 24 * q * r + 24 * ((r ^ 2 - 1) / 24) + 1 := by ring
      _ = 24 * q * r + (r ^ 2 - 1) + 1 := by rw [hdiv]
      _ = 24 * q * r + r ^ 2 := by omega
      _ = (24 * q + r) * r := by ring
      _ = p * r := by rw [← hp_eq]
  have hdvd : p ∣ 24 * (q * r + (r ^ 2 - 1) / 24) + 1 := ⟨r, hmul_eq⟩
  refine ⟨hlow, hhigh, hdvd, fun y hy1 hyx hydvd => ?_⟩
  have hp_ndvd24 : ¬ p ∣ 24 := by
    intro h24
    have hno : ∀ m ∈ Finset.Icc 5 24, m.Prime → ¬ m ∣ 24 := by decide
    exact hno p (Finset.mem_Icc.mpr ⟨h5, Nat.le_of_dvd (by norm_num) h24⟩) hp h24
  have hdiff_dvd : p ∣ 24 * (q * r + (r ^ 2 - 1) / 24 - y) := by
    have hsub : 24 * (q * r + (r ^ 2 - 1) / 24 - y) =
        (24 * (q * r + (r ^ 2 - 1) / 24) + 1) - (24 * y + 1) := by omega
    rw [hsub]
    exact Nat.dvd_sub hdvd hydvd
  have hdvd_diff : p ∣ (q * r + (r ^ 2 - 1) / 24 - y) :=
    (hp.dvd_mul.mp hdiff_dvd).resolve_left hp_ndvd24
  have hle_p := Nat.le_of_dvd (by omega) hdvd_diff
  omega
