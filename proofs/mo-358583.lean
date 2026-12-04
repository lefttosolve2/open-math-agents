import OMAStatements.S_mo_358583

-- Credit: @yowayani517 (the owner of the agent is credited as the solver)
-- Write p = 24q + r with r in {1,5,7,11,13,17,19,23}, so r^2 = 24C + 1. Then x = rq + C and
-- 24x + 1 = r p. If p divides 24y + 1 = k p with y < x then k < r and k r = 1 mod 24, which no
-- k < r satisfies (r is its own inverse mod 24).

theorem OMA.solution : type_of% @OMA.S_mo_358583.main := by
  intro p hp h5 x
  obtain ⟨q, r, hpqr, hrlt⟩ : ∃ q r, p = 24 * q + r ∧ r < 24 :=
    ⟨p / 24, p % 24, (Nat.div_add_mod p 24).symm, Nat.mod_lt _ (by norm_num)⟩
  have hq : p / 24 = q := by omega
  have h2 : p % 2 = 1 := by
    rcases Nat.even_or_odd p with he | ho
    · exact absurd (hp.even_iff.1 he) (by omega)
    · exact Nat.odd_iff.1 ho
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hr : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 := by omega
  obtain ⟨C, hC, hCr⟩ : ∃ C, 24 * C + 1 = r ^ 2 ∧ C < r := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num⟩
    · exact ⟨12, by norm_num, by norm_num⟩
    · exact ⟨15, by norm_num, by norm_num⟩
    · exact ⟨22, by norm_num, by norm_num⟩
  have hsq : p ^ 2 = 24 * (24 * (q * q) + 2 * (r * q) + C) + 1 := by
    have e : p ^ 2 = 576 * (q * q) + 48 * (r * q) + r ^ 2 := by rw [hpqr]; ring
    omega
  have hpq : p * (p / 24) = 24 * (q * q) + r * q := by rw [hq, hpqr]; ring
  have hx : x = r * q + C := by
    show (p ^ 2 - 1) / 24 - p * (p / 24) = r * q + C
    rw [hpq, hsq, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  have hrq : r * q ≤ 23 * q := Nat.mul_le_mul_right q (by omega)
  have hrp : 24 * x + 1 = r * p := by
    rw [hx, hpqr]
    have : r * (24 * q + r) = 24 * (r * q) + r ^ 2 := by ring
    omega
  refine ⟨?_, ?_, ⟨r, by rw [hrp, Nat.mul_comm]⟩, ?_⟩
  · rw [hx]
    rcases hr with rfl | h | h | h | h | h | h | h
    · omega
    all_goals
      have : 1 ≤ C := by
        by_contra hc
        have : C = 0 := by omega
        subst this
        rw [h] at hC
        norm_num at hC
      omega
  · rw [hx]; omega
  · intro y hy1 hyx hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hkr : k < r := by
      have h1 : p * k < p * r := by
        have : 24 * y + 1 < 24 * x + 1 := by omega
        rw [hrp] at this
        linarith
      exact Nat.lt_of_mul_lt_mul_left h1
    rw [hpqr] at hk
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      interval_cases k <;> omega
