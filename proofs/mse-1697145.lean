import OMAStatements.S_mse_1697145

open OMA.S_mse_1697145


namespace OMA.S_mse_1697145

lemma two_pow_modEq_of_modEq {p n r : ℕ} (h : n % 36 = r)
    (hp : 2 ^ 36 ≡ 1 [MOD p]) : 2 ^ n ≡ 2 ^ r [MOD p] := by
  have hn : n ≡ r [MOD 36] := by
    rw [← h]
    exact (Nat.mod_modEq n 36).symm
  have hr : r ≤ n := by
    rw [← h]
    exact Nat.mod_le n 36
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_exists_eq_add hr).mp hn.symm
  rw [hq, pow_add, pow_mul]
  have hpq : (2 ^ 36) ^ q ≡ 1 ^ q [MOD p] := hp.pow q
  simpa using ((Nat.ModEq.refl (2 ^ r)).mul hpq : 2 ^ r * (2 ^ 36) ^ q ≡ 2 ^ r * 1 ^ q [MOD p])

lemma prime_dvd_coefficient_mul_pow_add_one {p r n j : ℕ}
    (hpdvd : p ∣ 140100870)
    (hpow : 2 ^ 36 ≡ 1 [MOD p])
    (hmod : n % 36 = r)
    (hres : 78557 * 2 ^ r + 1 ≡ 0 [MOD p]) :
    p ∣ coefficient j * 2 ^ n + 1 := by
  have hcoef : coefficient j ≡ 78557 [MOD p] := by
    unfold coefficient
    have hzero : 140100870 * j ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hpdvd j)
    simpa using ((Nat.ModEq.refl 78557).add hzero : 78557 + 140100870*j ≡ 78557 + 0 [MOD p])
  have h2 : 2 ^ n ≡ 2 ^ r [MOD p] := two_pow_modEq_of_modEq hmod hpow
  have hprod : coefficient j * 2 ^ n ≡ 78557 * 2 ^ r [MOD p] := hcoef.mul h2
  have hsum : coefficient j * 2 ^ n + 1 ≡ 78557 * 2 ^ r + 1 [MOD p] :=
    hprod.add (Nat.ModEq.refl 1 : 1 ≡ 1 [MOD p])
  have hzero : coefficient j * 2 ^ n + 1 ≡ 0 [MOD p] := hsum.trans hres
  exact Nat.modEq_zero_iff_dvd.mp hzero

lemma not_prime_case {p r n j : ℕ}
    (hp : p.Prime)
    (hpdvd : p ∣ 140100870)
    (hpow : 2 ^ 36 ≡ 1 [MOD p])
    (hp_lt : p < 78557)
    (hres : 78557 * 2 ^ r + 1 ≡ 0 [MOD p])
    (hmod : n % 36 = r) :
    ¬ (coefficient j * 2 ^ n + 1).Prime := by
  have hd : p ∣ coefficient j * 2 ^ n + 1 :=
    prime_dvd_coefficient_mul_pow_add_one hpdvd hpow hmod hres
  apply Nat.not_prime_of_dvd_of_lt hd hp.two_le
  have hcoef : 78557 ≤ coefficient j := by
    unfold coefficient
    nlinarith
  have hpowpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  nlinarith

end OMA.S_mse_1697145

theorem OMA.solution : type_of% @OMA.S_mse_1697145.main := by
  intro j
  constructor
  · unfold coefficient
    use 39278 + 70050435*j
    omega
  · intro n
    have hlt : n % 36 < 36 := Nat.mod_lt _ (by norm_num)
    interval_cases h : n % 36
    · exact not_prime_case (p:=3) (r:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=5) (r:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=73) (r:=3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=5) (r:=5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=7) (r:=7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=5) (r:=9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=13) (r:=11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=5) (r:=13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=14) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=19) (r:=15) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=5) (r:=17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=18) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=7) (r:=19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=5) (r:=21) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=22) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=13) (r:=23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=24) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=5) (r:=25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=26) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=37) (r:=27) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=28) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=5) (r:=29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=30) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=7) (r:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=32) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=5) (r:=33) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=3) (r:=34) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact not_prime_case (p:=13) (r:=35) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
