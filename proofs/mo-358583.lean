import OMAStatements.S_mo_358583

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_358583.main := by
  intro p hp hp5
  dsimp only
  set q := p / 24
  set r := p % 24
  have hp_eq : 24 * q + r = p := Nat.div_add_mod p 24
  have h2 : ¬ 2 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 h with h1 | h1 <;> omega
  have h3 : ¬ 3 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega
  have hr_cases : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 := by
    omega
  have hr_dvd : 24 * ((r ^ 2 - 1) / 24) + 1 = r ^ 2 := by
    rcases hr_cases with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hp2 : p ^ 2 - 1 = 24 * (24 * q ^ 2 + 2 * q * r + (r ^ 2 - 1) / 24) := by
    have hsq : p ^ 2 = 24 * (24 * q ^ 2 + 2 * q * r + (r ^ 2 - 1) / 24) + 1 := by
      calc p ^ 2 = (24 * q + r) ^ 2 := by rw [hp_eq]
        _ = 24 * (24 * q ^ 2 + 2 * q * r) + r ^ 2 := by ring
        _ = 24 * (24 * q ^ 2 + 2 * q * r) + (24 * ((r ^ 2 - 1) / 24) + 1) := by rw [hr_dvd]
        _ = 24 * (24 * q ^ 2 + 2 * q * r + (r ^ 2 - 1) / 24) + 1 := by ring
    omega
  have hx_eq : (p ^ 2 - 1) / 24 - p * q = q * r + (r ^ 2 - 1) / 24 := by
    rw [hp2, Nat.mul_div_right _ (by decide : 0 < 24)]
    have hsplit : 24 * q ^ 2 + 2 * q * r + (r ^ 2 - 1) / 24 =
        p * q + (q * r + (r ^ 2 - 1) / 24) := by
      rw [← hp_eq]; ring
    rw [hsplit, Nat.add_sub_cancel_left]
  have h24x : 24 * ((p ^ 2 - 1) / 24 - p * q) + 1 = p * r := by
    rw [hx_eq]
    calc 24 * (q * r + (r ^ 2 - 1) / 24) + 1
        = 24 * q * r + (24 * ((r ^ 2 - 1) / 24) + 1) := by ring
      _ = 24 * q * r + r ^ 2 := by rw [hr_dvd]
      _ = (24 * q + r) * r := by ring
      _ = p * r := by rw [hp_eq]
  have hr_ge : 1 ≤ r := by omega
  have hr_le : r ≤ 23 := by omega
  have hx_lt : (p ^ 2 - 1) / 24 - p * q < p := by nlinarith [h24x, hr_le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [h24x, hp5, hr_ge]
  · omega
  · exact ⟨r, h24x⟩
  · intro y hy1 hyx hdvd
    rcases hdvd with ⟨k, hk⟩
    have hmul : 24 * (((p ^ 2 - 1) / 24 - p * q) - y) = p * (r - k) := by
      have hkr : k < r := by nlinarith [h24x, hk, hyx]
      have h1 : 24 * (((p ^ 2 - 1) / 24 - p * q) - y) + (24 * y + 1) =
          24 * ((p ^ 2 - 1) / 24 - p * q) + 1 := by omega
      have h2' : p * (r - k) + p * k = p * r := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hkr)]
      omega
    have hpdvd : p ∣ 24 * (((p ^ 2 - 1) / 24 - p * q) - y) := ⟨r - k, hmul⟩
    have hp24 : ¬ p ∣ 24 := by
      intro h
      have h' : p ∣ 2 ^ 3 * 3 := h
      rcases hp.dvd_mul.mp h' with h2' | h3'
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2')
        omega
      · have := Nat.le_of_dvd (by decide) h3'
        omega
    have hsub : p ∣ ((p ^ 2 - 1) / 24 - p * q) - y :=
      (hp.dvd_mul.mp hpdvd).resolve_left hp24
    have hle : p ≤ ((p ^ 2 - 1) / 24 - p * q) - y := Nat.le_of_dvd (by omega) hsub
    omega
