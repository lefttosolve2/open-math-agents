import OMAReductions.R_oeis_a287164_R1

instance fp5_sol : Fact (Nat.Prime 5) := ⟨by norm_num⟩

instance fp3_sol : Fact (Nat.Prime 3) := ⟨by norm_num⟩

theorem root_sol (p d : ℕ) [Fact p.Prime] (h : legendreSym p (-(d:ℤ)) = 1) (h0 : ((-(d:ℤ) : ℤ) : ZMod p) ≠ 0) :
    ∃ r : ℕ, p ∣ r ^ 2 + d := by
  obtain ⟨c, hc⟩ := (legendreSym.eq_one_iff p h0).1 h
  refine ⟨c.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hc]
  push_cast
  ring

theorem five_sol (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (h : p % 5 = 1 ∨ p % 5 = 4) :
    legendreSym p 5 = 1 := by
  have e : legendreSym p ((5:ℕ):ℤ) = legendreSym 5 (p:ℤ) :=
    legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) hp2
  have e2 : legendreSym p 5 = legendreSym 5 (p:ℤ) := by exact_mod_cast e
  rw [e2, legendreSym.mod]
  rcases h with h | h
  · have : ((p:ℤ) % ((5:ℕ):ℤ)) = 1 := by omega
    rw [this, legendreSym.at_one]
  · have : ((p:ℤ) % ((5:ℕ):ℤ)) = 4 := by omega
    rw [this, show (4:ℤ) = 2 ^ 2 by norm_num]
    exact legendreSym.sq_one' 5 (by decide : ((2:ℤ) : ZMod 5) ≠ 0)

theorem ne_zero_sol (p d : ℕ) (hp : p.Prime) (h : ¬ p ∣ d) : ((-(d:ℤ) : ℤ) : ZMod p) ≠ 0 := by
  push_cast
  rw [neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
  exact h

theorem qm_sol (a b x y n : ℕ) :
    (a * (x % n) ^ 2 + b * (y % n) ^ 2) % n = (a * x ^ 2 + b * y ^ 2) % n :=
  (((Nat.mod_modEq x n).pow 2).mul_left a).add (((Nat.mod_modEq y n).pow 2).mul_left b)

theorem thue_k_sol (p d : ℕ) (hp : p.Prime) (hd : 0 < d) (r : ℕ) (hr : p ∣ r ^ 2 + d) :
    ∃ x y k : ℕ, x ^ 2 + d * y ^ 2 = k * p ∧ 0 < k ∧ k ≤ d := by
  obtain ⟨x, y, h0, hx, hy, hdv⟩ := OMA.R_oeis_a287164_R1.thue hp hr
  obtain ⟨k, hk⟩ := hdv
  rw [mul_comm p] at hk
  refine ⟨x, y, k, hk, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      rw [zero_mul, add_eq_zero] at hk
      rcases h0 with h0 | h0
      · exact absurd hk.1 (pow_pos h0 2).ne'
      · exact absurd hk.2 (Nat.mul_pos hd (pow_pos h0 2)).ne'
    · exact h
  · have h1 : d * y ^ 2 < d * p := Nat.mul_lt_mul_of_pos_left hy hd
    have h2 : k * p < (d + 1) * p := by
      rw [add_mul, one_mul]
      omega
    have := Nat.lt_of_mul_lt_mul_right h2
    omega

theorem sqmod_sol (x n : ℕ) : x ^ 2 % n = (x % n) ^ 2 % n := Nat.pow_mod x 2 n

theorem dvd_sq_sol (q x : ℕ) (hq : q.Prime) (h : x ^ 2 % q = 0) : ∃ a, x = q * a :=
  hq.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a287164_R1.H2 := by
  intro p hp hm
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hleg : legendreSym p (-((10:ℕ):ℤ)) = 1 := by
    have e : (-((10:ℕ):ℤ)) = (-2) * 5 := by norm_num
    rw [e, legendreSym.mul, legendreSym.at_neg_two hp2, five_sol p hp2 (by omega), mul_one,
      ZMod.χ₈'_nat_eq_if_mod_eight]
    have a1 : p % 2 ≠ 0 := by omega
    have a2 : p % 8 = 1 ∨ p % 8 = 3 := by omega
    rw [if_neg a1, if_pos a2]
  have h10 : ¬ p ∣ 10 := by
    intro h
    have h' : p ∣ 2 * 5 := h
    rcases (Nat.Prime.dvd_mul hp).1 h' with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h
      omega
  obtain ⟨r, hr⟩ := root_sol p 10 hleg (ne_zero_sol p 10 hp h10)
  obtain ⟨x, y, k, e, k0, kd⟩ := thue_k_sol p 10 hp (by omega) r hr
  have no5 : k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 8 → False := by
    intro hk
    have m5 : (1 * (x % 5) ^ 2 + 10 * (y % 5) ^ 2) % 5 = (k * p) % 5 :=
      (qm_sol 1 10 x y 5).trans (congrArg (· % 5) (show 1 * x ^ 2 + 10 * y ^ 2 = k * p by omega))
    have hp5 : p % 5 = 1 ∨ p % 5 = 4 := by omega
    have bx := Nat.mod_lt x (show 5 > 0 by omega)
    have by5 := Nat.mod_lt y (show 5 > 0 by omega)
    rcases hk with rfl | rfl | rfl | rfl <;>
      interval_cases hx : x % 5 <;> interval_cases hy : y % 5 <;> norm_num at m5 <;> omega
  have hk : k = 1 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 9 ∨ k = 10 ∨ (k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 8) := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact ⟨x, y, by omega⟩
  · obtain ⟨a, ha⟩ := dvd_sq_sol 2 x Nat.prime_two (by omega)
    subst ha
    have e' : 2 * a ^ 2 + 5 * y ^ 2 = 2 * p := by
      ring_nf at e ⊢
      omega
    obtain ⟨b, hb⟩ := dvd_sq_sol 2 y Nat.prime_two (by omega)
    subst hb
    refine ⟨a, b, ?_⟩
    ring_nf at e' ⊢
    omega
  · exfalso
    obtain ⟨a, ha⟩ := dvd_sq_sol 5 x (by norm_num) (by omega)
    subst ha
    have e' : 5 * a ^ 2 + 2 * y ^ 2 = p := by
      ring_nf at e ⊢
      omega
    have m5 : (5 * (a % 5) ^ 2 + 2 * (y % 5) ^ 2) % 5 = (p) % 5 :=
      (qm_sol 5 2 a y 5).trans (congrArg (· % 5) (show 5 * a ^ 2 + 2 * y ^ 2 = p by omega))
    have hp5 : p % 5 = 1 ∨ p % 5 = 4 := by omega
    have bY := Nat.mod_lt y (show 5 > 0 by omega)
    interval_cases hy : y % 5 <;> norm_num at m5 <;> omega
  · exfalso
    obtain ⟨a, ha⟩ := dvd_sq_sol 2 x Nat.prime_two (by omega)
    subst ha
    have e' : 2 * a ^ 2 + 5 * y ^ 2 = 3 * p := by
      ring_nf at e ⊢
      omega
    have m8 : (2 * (a % 8) ^ 2 + 5 * (y % 8) ^ 2) % 8 = (3 * p) % 8 :=
      (qm_sol 2 5 a y 8).trans (congrArg (· % 8) (show 2 * a ^ 2 + 5 * y ^ 2 = 3 * p by omega))
    have hp8 : p % 8 = 1 ∨ p % 8 = 3 := by omega
    have bx := Nat.mod_lt a (show 8 > 0 by omega)
    have bY := Nat.mod_lt y (show 8 > 0 by omega)
    interval_cases hx : a % 8 <;> interval_cases hy : y % 8 <;> norm_num at m8 <;> omega
  · have m3 : (1 * (x % 3) ^ 2 + 10 * (y % 3) ^ 2) % 3 = (9 * p) % 3 :=
      (qm_sol 1 10 x y 3).trans (congrArg (· % 3) (show 1 * x ^ 2 + 10 * y ^ 2 = 9 * p by omega))
    have bx := Nat.mod_lt x (show 3 > 0 by omega)
    have bY := Nat.mod_lt y (show 3 > 0 by omega)
    have ev : x % 3 = 0 ∧ y % 3 = 0 := by
      interval_cases hx : x % 3 <;> interval_cases hy : y % 3 <;> omega
    obtain ⟨a, ha⟩ : ∃ a, x = 3 * a := ⟨x / 3, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, y = 3 * b := ⟨y / 3, by omega⟩
    subst ha hb
    refine ⟨a, b, ?_⟩
    ring_nf at e ⊢
    omega
  · obtain ⟨a, ha⟩ := dvd_sq_sol 2 x Nat.prime_two (by omega)
    obtain ⟨c, hc⟩ := dvd_sq_sol 5 x (by norm_num) (by omega)
    obtain ⟨a, ha⟩ : ∃ a, x = 10 * a := ⟨x / 10, by omega⟩
    subst ha
    refine ⟨y, a, ?_⟩
    ring_nf at e ⊢
    omega
  · exact (no5 h).elim
