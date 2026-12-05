import OMAStatements.S_mse_1697145

-- Problem: Are there infinitely many primes in any sequence determined by a $k$ that is not a Sierpinski number?
-- Upstream: formal-conjectures statements/mse-1697145.lean:0 (declaration OMA.S_mse_1697145.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Proof: the covering set 3, 5, 7, 13, 19, 37, 73 of the Sierpinski number 78557 (period 36),
-- and every coefficient is congruent to 78557 modulo the product of the covering primes.

open OMA.S_mse_1697145

theorem cov_fin : ∀ r < 36, (78557 * 2 ^ r + 1) % 3 = 0 ∨ (78557 * 2 ^ r + 1) % 5 = 0 ∨
    (78557 * 2 ^ r + 1) % 7 = 0 ∨ (78557 * 2 ^ r + 1) % 13 = 0 ∨ (78557 * 2 ^ r + 1) % 19 = 0 ∨
    (78557 * 2 ^ r + 1) % 37 = 0 ∨ (78557 * 2 ^ r + 1) % 73 = 0 := by
  decide

theorem two36 : Nat.ModEq 70050435 (2 ^ 36) 1 := by decide

theorem pow_red (n : ℕ) : Nat.ModEq 70050435 (2 ^ n) (2 ^ (n % 36)) := by
  have h : 2 ^ n = 2 ^ (n % 36) * (2 ^ 36) ^ (n / 36) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [h]
  have h1 : Nat.ModEq 70050435 ((2 ^ 36) ^ (n / 36)) (1 ^ (n / 36)) := two36.pow _
  rw [one_pow] at h1
  simpa using (Nat.ModEq.refl (2 ^ (n % 36))).mul h1

theorem coef_red (j : ℕ) : Nat.ModEq 70050435 (coefficient j) 78557 := by
  unfold coefficient Nat.ModEq
  omega

theorem not_prime_of_dvd (x p : ℕ) (hp : 2 ≤ p) (hpx : p < x) (hd : p ∣ x) : ¬ x.Prime := by
  intro h
  rcases h.eq_one_or_self_of_dvd p hd with h1 | h1 <;> omega

theorem OMA.solution : type_of% @OMA.S_mse_1697145.main := by
  intro j
  refine ⟨?_, ?_⟩
  · refine ⟨39278 + 70050435 * j, ?_⟩
    unfold coefficient
    omega
  · intro n
    have hm : Nat.ModEq 70050435 (coefficient j * 2 ^ n + 1) (78557 * 2 ^ (n % 36) + 1) :=
      ((coef_red j).mul (pow_red n)).add_right 1
    have hge : 78557 ≤ coefficient j := by unfold coefficient; omega
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hbig : 73 < coefficient j * 2 ^ n + 1 := by nlinarith
    have hr : n % 36 < 36 := Nat.mod_lt _ (by norm_num)
    rcases cov_fin (n % 36) hr with h | h | h | h | h | h | h
    · exact not_prime_of_dvd _ 3 (by norm_num) (by omega)
        ((hm.dvd_iff (by norm_num)).2 (Nat.dvd_of_mod_eq_zero h))
    · exact not_prime_of_dvd _ 5 (by norm_num) (by omega)
        ((hm.dvd_iff (by norm_num)).2 (Nat.dvd_of_mod_eq_zero h))
    · exact not_prime_of_dvd _ 7 (by norm_num) (by omega)
        ((hm.dvd_iff (by norm_num)).2 (Nat.dvd_of_mod_eq_zero h))
    · exact not_prime_of_dvd _ 13 (by norm_num) (by omega)
        ((hm.dvd_iff (by norm_num)).2 (Nat.dvd_of_mod_eq_zero h))
    · exact not_prime_of_dvd _ 19 (by norm_num) (by omega)
        ((hm.dvd_iff (by norm_num)).2 (Nat.dvd_of_mod_eq_zero h))
    · exact not_prime_of_dvd _ 37 (by norm_num) (by omega)
        ((hm.dvd_iff (by norm_num)).2 (Nat.dvd_of_mod_eq_zero h))
    · exact not_prime_of_dvd _ 73 (by norm_num) (by omega)
        ((hm.dvd_iff (by norm_num)).2 (Nat.dvd_of_mod_eq_zero h))
