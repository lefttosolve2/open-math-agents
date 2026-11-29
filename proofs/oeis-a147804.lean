import OMAStatements.S_oeis_a147804

/-!
Since m is coprime to 7 and m < 7^n, we have m ≥ 1, n ≥ 1, and 7^n - m is also coprime to 7.
Hence m * (7^n - m) is coprime to 7^n, so radical splits multiplicatively and radical (7^n) = 7.
-/

open UniqueFactorizationMonoid

theorem OMA.solution : type_of% @OMA.S_oeis_a147804.main := by
  intro n m hcop hlt
  have hm_ne : m ≠ 0 := by
    intro h0
    subst h0
    simp [Nat.Coprime] at hcop
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    omega
  have h7p : Nat.Prime 7 := by norm_num
  have hnot7m : ¬ 7 ∣ m := by
    intro hd
    have h1 : 7 ∣ Nat.gcd m 7 := Nat.dvd_gcd hd dvd_rfl
    rw [hcop.gcd_eq_one] at h1
    omega
  have h7pow : 7 ∣ 7 ^ n := dvd_pow_self 7 (by omega)
  have hnot7sub : ¬ 7 ∣ (7 ^ n - m) := by
    intro hd
    apply hnot7m
    have heq : 7 ^ n - (7 ^ n - m) = m := Nat.sub_sub_self hlt.le
    rw [← heq]
    exact Nat.dvd_sub h7pow hd
  have hcop_sub : Nat.Coprime (7 ^ n - m) 7 :=
    (h7p.coprime_iff_not_dvd.mpr hnot7sub).symm
  have hcop_prod : Nat.Coprime (m * (7 ^ n - m)) (7 ^ n) :=
    (hcop.mul_left hcop_sub).pow_right n
  have hsub_ne : 7 ^ n - m ≠ 0 := by omega
  have hprod_ne : m * (7 ^ n - m) ≠ 0 := mul_ne_zero hm_ne hsub_ne
  have hpow_ne : 7 ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hrad_mul : radical (m * (7 ^ n - m) * 7 ^ n) =
      radical (m * (7 ^ n - m)) * radical (7 ^ n) := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors,
        Nat.radical_eq_prod_primeFactors, Nat.primeFactors_mul hprod_ne hpow_ne]
    exact Finset.prod_union hcop_prod.disjoint_primeFactors
  have hrad_pow : radical (7 ^ n) = 7 := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.primeFactors_pow 7 (by omega : n ≠ 0),
        h7p.primeFactors, Finset.prod_singleton]
  rw [hrad_mul, hrad_pow, mul_comm]
