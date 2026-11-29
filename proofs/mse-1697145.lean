import OMAStatements.S_mse_1697145

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_mse_1697145

private def coverPrimes : List ℕ := [3, 5, 7, 13, 19, 37, 73]

private lemma cover_exists :
    ∀ r : Fin 36, ∃ p ∈ coverPrimes, (78557 * 2 ^ r.val + 1) % p = 0 := by
  decide

private lemma cover_props :
    ∀ p ∈ coverPrimes, 1 < p ∧ p ≤ 73 ∧ 140100870 % p = 0 ∧ 2 ^ 36 % p = 1 := by
  decide

private lemma two_pow_modEq {p : ℕ} (hp1 : 1 < p) (h36 : 2 ^ 36 % p = 1) (n : ℕ) :
    2 ^ n ≡ 2 ^ (n % 36) [MOD p] := by
  have hbase : 2 ^ 36 ≡ 1 [MOD p] := by
    rw [Nat.ModEq, h36, Nat.mod_eq_of_lt hp1]
  have hq : (2 ^ 36) ^ (n / 36) ≡ 1 [MOD p] := by
    simpa using hbase.pow (n / 36)
  have hmul : (2 ^ 36) ^ (n / 36) * 2 ^ (n % 36) ≡ 1 * 2 ^ (n % 36) [MOD p] :=
    hq.mul_right (2 ^ (n % 36))
  have hpow : 2 ^ n = (2 ^ 36) ^ (n / 36) * 2 ^ (n % 36) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  simpa [hpow] using hmul

theorem OMA.solution : type_of% @OMA.S_mse_1697145.main := by
  intro j
  constructor
  · exact ⟨39278 + 70050435 * j, by unfold coefficient; omega⟩
  · intro n hprime
    obtain ⟨p, hp_mem, hdiv⟩ := cover_exists ⟨n % 36, Nat.mod_lt n (by omega)⟩
    obtain ⟨hp1, hp73, hstep, h36⟩ := cover_props p hp_mem
    have hcoeff : coefficient j ≡ 78557 [MOD p] := by
      unfold coefficient
      have h0 : 140100870 ≡ 0 [MOD p] := by
        simpa [Nat.ModEq] using hstep
      simpa using (h0.mul_right j).add_left 78557
    have hpow := two_pow_modEq hp1 h36 n
    have hterm : coefficient j * 2 ^ n + 1 ≡ 78557 * 2 ^ (n % 36) + 1 [MOD p] :=
      (hcoeff.mul hpow).add_right 1
    have hdvd : p ∣ coefficient j * 2 ^ n + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [hterm]
      exact hdiv
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    have hge : 78558 ≤ coefficient j * 2 ^ n + 1 := by
      have hc : 78557 ≤ coefficient j := by unfold coefficient; omega
      nlinarith
    rcases hprime.eq_one_or_self_of_dvd p hdvd with rfl | hEq <;> omega
