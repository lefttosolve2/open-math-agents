import OMAStatements.S_oeis_a147802

/-!
Since m is coprime to 3 and m < 3^n, we have m ≥ 1, n ≥ 1, and 3^n - m is also coprime to 3.
Hence m * (3^n - m) is coprime to 3^n, so radical splits multiplicatively and radical (3^n) = 3.
-/

open UniqueFactorizationMonoid

theorem OMA.solution : type_of% @OMA.S_oeis_a147802.main := by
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
  have h3p : Nat.Prime 3 := by norm_num
  have hnot3m : ¬ 3 ∣ m := by
    intro hd
    have h1 : 3 ∣ Nat.gcd m 3 := Nat.dvd_gcd hd dvd_rfl
    rw [hcop.gcd_eq_one] at h1
    omega
  have h3pow : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
  have hnot3sub : ¬ 3 ∣ (3 ^ n - m) := by
    intro hd
    apply hnot3m
    have heq : 3 ^ n - (3 ^ n - m) = m := Nat.sub_sub_self hlt.le
    rw [← heq]
    exact Nat.dvd_sub h3pow hd
  have hcop_sub : Nat.Coprime (3 ^ n - m) 3 :=
    (h3p.coprime_iff_not_dvd.mpr hnot3sub).symm
  have hcop_prod : Nat.Coprime (m * (3 ^ n - m)) (3 ^ n) :=
    (hcop.mul_left hcop_sub).pow_right n
  have hsub_ne : 3 ^ n - m ≠ 0 := by omega
  have hprod_ne : m * (3 ^ n - m) ≠ 0 := mul_ne_zero hm_ne hsub_ne
  have hpow_ne : 3 ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hrad_mul : radical (m * (3 ^ n - m) * 3 ^ n) =
      radical (m * (3 ^ n - m)) * radical (3 ^ n) := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors,
        Nat.radical_eq_prod_primeFactors, Nat.primeFactors_mul hprod_ne hpow_ne]
    exact Finset.prod_union hcop_prod.disjoint_primeFactors
  have hrad_pow : radical (3 ^ n) = 3 := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.primeFactors_pow 3 (by omega : n ≠ 0),
        h3p.primeFactors, Finset.prod_singleton]
  rw [hrad_mul, hrad_pow, mul_comm]
