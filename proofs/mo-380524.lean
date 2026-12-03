import OMAStatements.S_mo_380524

namespace OMA.P_mo_380524

theorem solution : type_of% @OMA.S_mo_380524.main := by
  intro G _ a b ha hb hne h4
  have hdvd : orderOf (a * b) ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hpos : 0 < orderOf (a * b) := by
    by_contra h0
    have h0' : orderOf (a * b) = 0 := by omega
    rw [h0', zero_dvd_iff] at hdvd
    omega
  have hle : orderOf (a * b) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have ha_mul : a * a = 1 := by simpa [sq] using ha
  have hb_mul : b * b = 1 := by simpa [sq] using hb
  interval_cases h : orderOf (a * b)
  · have hab1 : a * b = 1 := by
      simpa [h] using pow_orderOf_eq_one (a * b)
    have heq : a = b := by
      calc a = a * (b * b) := by rw [hb_mul, mul_one]
        _ = (a * b) * b := by rw [mul_assoc]
        _ = b := by rw [hab1, one_mul]
    exact absurd (by rw [heq]) hne
  · have hab2 : (a * b) ^ 2 = 1 := by
      simpa [h] using pow_orderOf_eq_one (a * b)
    have hcomm : a * b = b * a := by
      have h1 : a * (a * b * a * b) * b = b * a := by
        calc a * (a * b * a * b) * b = (a * a) * (b * a) * (b * b) := by simp only [mul_assoc]
          _ = b * a := by rw [ha_mul, hb_mul, one_mul, mul_one]
      have h2 : a * b * a * b = 1 := by simpa [sq, mul_assoc] using hab2
      rw [h2, mul_one] at h1
      exact h1
    exact absurd hcomm hne
  · omega
  · rfl

end OMA.P_mo_380524

theorem OMA.solution : type_of% @OMA.S_mo_380524.main :=
  OMA.P_mo_380524.solution
