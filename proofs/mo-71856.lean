import OMAStatements.S_mo_71856

-- Compare the Euler factors at 2, 3 and 6 before taking their products.
private theorem primeFactor (p : Nat.Primes) :
    (1 - ((p : ℂ) ^ 2)⁻¹)⁻¹ * (1 - ((p : ℂ) ^ 3)⁻¹)⁻¹ /
      (1 - ((p : ℂ) ^ 6)⁻¹)⁻¹ = 1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2) := by
  let x : ℂ := p
  change (1 - (x ^ 2)⁻¹)⁻¹ * (1 - (x ^ 3)⁻¹)⁻¹ / (1 - (x ^ 6)⁻¹)⁻¹ =
    1 - 1 / (x - x ^ 2)
  have hp : 1 < (p : ℕ) := p.prop.one_lt
  have hx0 : x ≠ 0 := by
    change ((p : ℕ) : ℂ) ≠ 0
    exact_mod_cast (show (p : ℕ) ≠ 0 by omega)
  have hx (k : ℕ) (hk : k ≠ 0) : x ^ k ≠ 1 := by
    change ((p : ℕ) : ℂ) ^ k ≠ 1
    exact_mod_cast (one_lt_pow₀ hp hk).ne'
  have hf (k : ℕ) (hk : k ≠ 0) :
      (1 - (x ^ k)⁻¹)⁻¹ = x ^ k / (x ^ k - 1) := by
    have hpow := pow_ne_zero k hx0
    have hsub : x ^ k - 1 ≠ 0 := sub_ne_zero.mpr (hx k hk)
    have heq : 1 - (x ^ k)⁻¹ = (x ^ k - 1) / x ^ k := by
      field_simp
    rw [heq, inv_div]
  rw [div_inv_eq_mul, hf 2 (by decide), hf 3 (by decide)]
  have h2 : x ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (hx 2 (by decide))
  have h3 : x ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr (hx 3 (by decide))
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (by simpa using (hx 1 (by decide)).symm)
  have hd : x - x ^ 2 ≠ 0 := by
    rw [show x - x ^ 2 = x * (1 - x) by ring]
    exact mul_ne_zero hx0 h1
  field_simp
  ring

private theorem bernoulliSix : bernoulli 6 = 1 / 42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  rw [bernoulli, bernoulli'_def]
  norm_num [Finset.sum_range_succ, h5, Nat.choose]

private theorem zetaSix : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by decide)
  norm_num [bernoulliSix, Nat.factorial, Rat.cast_div] at h
  rw [h]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_71856.main := by
  have h2 := riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)
  have h3 := riemannZeta_eulerProduct_hasProd (s := 3) (by norm_num)
  have h6 := riemannZeta_eulerProduct_hasProd (s := 6) (by norm_num)
  have hz : riemannZeta 6 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have h := (h2.mul h3).div₀ h6 hz
  simp only [Complex.cpow_neg, Complex.cpow_ofNat, primeFactor] at h
  rw [h.tprod_eq, riemannZeta_two, zetaSix]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring
