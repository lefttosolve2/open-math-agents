import OMAStatements.S_mo_215368

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_215368

private lemma pow_ge_self_add (m n : ℕ) (hm : 2 ≤ m) (hn : 3 ≤ n) :
    m + 5 ≤ 2 * m ^ n := by
  have h1 : 2 ^ 3 ≤ m ^ n := by
    calc 2 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
      _ ≤ m ^ n := Nat.pow_le_pow_right (by omega) hn
  have h2 : m ^ 2 ≤ m ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private lemma main_aux : ∀ n : ℕ, 2 < n → ∀ a b : ℤ,
    (b ^ 2 = a ^ (2 * n) + a - 3 ↔ (a = 3 ∧ (b = 3 ^ n ∨ b = -3 ^ n))) := by
  intro n hn a b
  constructor
  · intro h
    have hpow_even : a ^ (2 * n) = (a ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm]
    by_cases ha3 : a = 3
    · refine ⟨ha3, ?_⟩
      subst ha3
      have hsq : b ^ 2 = ((3 : ℤ) ^ n) ^ 2 := by
        rw [h, hpow_even]; ring
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    · exfalso
      by_cases ha4 : 4 ≤ a
      · have han : a ≤ a ^ n := by
          have ha1 : (1 : ℤ) ≤ a := by omega
          calc a = a ^ 1 := (pow_one a).symm
            _ ≤ a ^ n := pow_le_pow_right₀ ha1 (by omega)
        have hlt1 : (a ^ n) ^ 2 < b ^ 2 := by
          rw [h, hpow_even]; omega
        have hlt2 : b ^ 2 < (a ^ n + 1) ^ 2 := by
          rw [h, hpow_even]; nlinarith
        have habs : a ^ n < |b| ∧ |b| < a ^ n + 1 := by
          have han0 : 0 ≤ a ^ n := by positivity
          constructor <;> nlinarith [sq_abs b, abs_nonneg b]
        omega
      · by_cases ha_neg : a ≤ -2
        · set m : ℕ := (-a).toNat with hm_def
          have hm2 : 2 ≤ m := by omega
          have ha_eq : a = -(m : ℤ) := by omega
          have hm_bound : (m : ℤ) + 5 ≤ 2 * (m : ℤ) ^ n := by
            exact_mod_cast pow_ge_self_add m n hm2 (by omega)
          have ha2n : a ^ (2 * n) = ((m : ℤ) ^ n) ^ 2 := by
            rw [ha_eq, pow_mul, neg_sq, ← pow_mul, mul_comm, pow_mul]
          have hlt1 : ((m : ℤ) ^ n - 1) ^ 2 < b ^ 2 := by
            rw [h, ha2n, ha_eq]
            have hexp : ((m : ℤ) ^ n - 1) ^ 2 = ((m : ℤ) ^ n) ^ 2 - 2 * (m : ℤ) ^ n + 1 := by ring
            linarith
          have hlt2 : b ^ 2 < ((m : ℤ) ^ n) ^ 2 := by
            rw [h, ha2n, ha_eq]; nlinarith
          have hmn1 : 0 ≤ (m : ℤ) ^ n - 1 := by
            have : (1 : ℤ) ≤ (m : ℤ) ^ n := one_le_pow₀ (by omega)
            omega
          have habs : (m : ℤ) ^ n - 1 < |b| ∧ |b| < (m : ℤ) ^ n := by
            constructor <;> nlinarith [sq_abs b, abs_nonneg b]
          omega
        · have hcases : a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
          rcases hcases with rfl | rfl | rfl | rfl
          · have h1 : (-1 : ℤ) ^ (2 * n) = 1 := by
              rw [pow_mul]; norm_num
            rw [h1] at h
            nlinarith [sq_nonneg b]
          · have h0 : (0 : ℤ) ^ (2 * n) = 0 := zero_pow (by omega)
            rw [h0] at h
            nlinarith [sq_nonneg b]
          · simp at h
            nlinarith [sq_nonneg b]
          · have h4 : (4 : ℤ) ∣ (2 : ℤ) ^ (2 * n) := by
              have : (2 : ℤ) ^ (2 * n) = 4 * (2 : ℤ) ^ (2 * n - 2) := by
                rw [show 2 * n = 2 + (2 * n - 2) by omega, pow_add]; norm_num
              rw [this]; exact dvd_mul_right 4 _
            obtain ⟨k, hk⟩ := h4
            rw [hk] at h
            have hmod : (b ^ 2) % 4 = 3 := by omega
            have hsqmod : (b ^ 2) % 4 = ((b % 4) ^ 2) % 4 := by
              rw [sq, sq, Int.mul_emod]
            have hbmod : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
            rcases hbmod with hb | hb | hb | hb <;> (rw [hb] at hsqmod; omega)
  · rintro ⟨rfl, rfl | rfl⟩
    · rw [← pow_mul, mul_comm]; ring
    · rw [neg_sq, ← pow_mul, mul_comm]; ring

end OMA.S_mo_215368

theorem OMA.solution : type_of% @OMA.S_mo_215368.main := OMA.S_mo_215368.main_aux
