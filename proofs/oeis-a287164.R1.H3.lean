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

theorem comp_sol (p x : ℕ) (y : ℤ) (e : (x:ℤ) ^ 2 + 6 * y ^ 2 = 5 * p) (h : (5:ℤ) ∣ (x:ℤ) + 3 * y) :
    ∃ a b : ℕ, 2 * a ^ 2 + 3 * b ^ 2 = p := by
  obtain ⟨a, ha⟩ := h
  have hx : (x:ℤ) = 5 * a - 3 * y := by omega
  have key : 2 * a ^ 2 + 3 * (y - a) ^ 2 = (p:ℤ) := by
    rw [hx] at e
    have : 5 * (2 * a ^ 2 + 3 * (y - a) ^ 2) = 5 * (p:ℤ) := by
      rw [← e]
      ring
    omega
  refine ⟨a.natAbs, (y - a).natAbs, ?_⟩
  have : ((2 * a.natAbs ^ 2 + 3 * (y - a).natAbs ^ 2 : ℕ) : ℤ) = (p:ℤ) := by
    push_cast
    rw [sq_abs, sq_abs]
    exact key
  exact_mod_cast this

theorem OMA.solution : OMA.R_oeis_a287164_R1.H3 := by
  intro p hp hm
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp3 : p % 3 = 2 := by omega
  have hleg : legendreSym p (-((6:ℕ):ℤ)) = 1 := by
    have e : (-((6:ℕ):ℤ)) = (-2) * 3 := by norm_num
    rw [e, legendreSym.mul, legendreSym.at_neg_two hp2]
    have l3 : legendreSym 3 (p:ℤ) = -1 := by
      rw [legendreSym.mod]
      have : ((p:ℤ) % ((3:ℕ):ℤ)) = 2 := by omega
      rw [this]
      have t : legendreSym 3 ((2:ℤ)) = -1 := by
        rw [legendreSym.at_two (by omega)]
        decide
      exact t
    rcases hm with h | h
    · have h4 : p % 4 = 1 := by omega
      have e3 : legendreSym p ((3:ℕ):ℤ) = legendreSym 3 (p:ℤ) :=
        (legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) h4 (by omega)).symm
      have e4 : legendreSym p 3 = -1 := by
        rw [← l3]
        exact_mod_cast e3
      have c : ZMod.χ₈' p = -1 := by
        rw [ZMod.χ₈'_nat_eq_if_mod_eight]
        have a1 : p % 2 ≠ 0 := by omega
        have a2 : ¬ (p % 8 = 1 ∨ p % 8 = 3) := by omega
        rw [if_neg a1, if_neg a2]
      rw [c, e4]
      norm_num
    · have h4 : p % 4 = 3 := by omega
      have e3 : legendreSym 3 (p:ℤ) = -legendreSym p ((3:ℕ):ℤ) :=
        legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 3) h4 (by norm_num)
      have e4 : legendreSym p 3 = 1 := by
        have : legendreSym p 3 = legendreSym p ((3:ℕ):ℤ) := by norm_num
        omega
      have c : ZMod.χ₈' p = 1 := by
        rw [ZMod.χ₈'_nat_eq_if_mod_eight]
        have a1 : p % 2 ≠ 0 := by omega
        have a2 : p % 8 = 1 ∨ p % 8 = 3 := by omega
        rw [if_neg a1, if_pos a2]
      rw [c, e4]
      norm_num
  have h6 : ¬ p ∣ 6 := by
    intro h
    have h' : p ∣ 2 * 3 := h
    rcases (Nat.Prime.dvd_mul hp).1 h' with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
      omega
  obtain ⟨r, hr⟩ := root_sol p 6 hleg (ne_zero_sol p 6 hp h6)
  obtain ⟨x, y, k, e, k0, k6⟩ := thue_k_sol p 6 hp (by omega) r hr
  have no1 : ∀ u v : ℕ, u ^ 2 + 6 * v ^ 2 = p → False := by
    intro u v h
    have m3 : (1 * (u % 3) ^ 2 + 6 * (v % 3) ^ 2) % 3 = (p) % 3 :=
      (qm_sol 1 6 u v 3).trans (congrArg (· % 3) (show 1 * u ^ 2 + 6 * v ^ 2 = p by omega))
    have bx := Nat.mod_lt u (show 3 > 0 by omega)
    interval_cases hx : u % 3 <;> omega
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (no1 x y (by omega)).elim
  · obtain ⟨a, ha⟩ := dvd_sq_sol 2 x Nat.prime_two (by omega)
    subst ha
    refine ⟨a, y, ?_⟩
    ring_nf at e ⊢
    omega
  · obtain ⟨a, ha⟩ := dvd_sq_sol 3 x Nat.prime_three (by omega)
    subst ha
    refine ⟨y, a, ?_⟩
    ring_nf at e ⊢
    omega
  · obtain ⟨a, ha⟩ := dvd_sq_sol 2 x Nat.prime_two (by omega)
    subst ha
    have e' : 2 * a ^ 2 + 3 * y ^ 2 = 2 * p := by
      ring_nf at e ⊢
      omega
    obtain ⟨b, hb⟩ := dvd_sq_sol 2 y Nat.prime_two (by omega)
    subst hb
    refine (no1 a b ?_).elim
    ring_nf at e' ⊢
    omega
  · have ez : (x:ℤ) ^ 2 + 6 * (y:ℤ) ^ 2 = 5 * p := by exact_mod_cast e
    have m5 : (1 * (x % 5) ^ 2 + 6 * (y % 5) ^ 2) % 5 = (5 * p) % 5 :=
      (qm_sol 1 6 x y 5).trans (congrArg (· % 5) (show 1 * x ^ 2 + 6 * y ^ 2 = 5 * p by omega))
    have bx := Nat.mod_lt x (show 5 > 0 by omega)
    have bY := Nat.mod_lt y (show 5 > 0 by omega)
    have cs : (x + 3 * y) % 5 = 0 ∨ x % 5 = (3 * y) % 5 := by
      rw [Nat.add_mod, Nat.mul_mod 3 y]
      interval_cases hx : x % 5 <;> interval_cases hy : y % 5 <;> omega
    rcases cs with c | c
    · refine comp_sol p x y ez ?_
      omega
    · refine comp_sol p x (-(y:ℤ)) (by rw [neg_sq]; exact ez) ?_
      omega
  · obtain ⟨a, ha⟩ := dvd_sq_sol 2 x Nat.prime_two (by omega)
    obtain ⟨c, hc⟩ := dvd_sq_sol 3 x Nat.prime_three (by omega)
    obtain ⟨a, ha⟩ : ∃ a, x = 6 * a := ⟨x / 6, by omega⟩
    subst ha
    refine (no1 y a ?_).elim
    ring_nf at e ⊢
    omega
