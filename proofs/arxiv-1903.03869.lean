import OMAStatements.S_arxiv_1903_03869

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03869.main := by
  intro f r
  ext n
  simp only [map_sum, coeff_C_mul, coeff_rescale, coeff_mk]
  have hI4 : Complex.I ^ 4 = 1 := by
    have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [h2]
      _ = 1 := by norm_num
  have hIpow : ∀ t : ℕ, Complex.I ^ t = Complex.I ^ (t % 4) := by
    intro t
    conv_lhs => rw [← Nat.div_add_mod t 4]
    rw [pow_add, pow_mul, hI4, one_pow, one_mul]
  set a : ℕ := (r % 4).toNat
  set t : ℕ := a + n
  have ha_cast : (a : ℤ) = r % 4 := Int.toNat_of_nonneg (Int.emod_nonneg r (by norm_num))
  have hmod_iff : ((n : ℤ) + r) % 4 = 0 ↔ t % 4 = 0 := by
    have h1 : ((t : ℕ) : ℤ) = r % 4 + (n : ℤ) := by
      simp only [t, Nat.cast_add, ha_cast]
    omega
  have hsum_eq : (∑ k ∈ Finset.range 4,
      Complex.I ^ (k * a) / 4 * ((Complex.I ^ k) ^ n * coeff n f)) =
      (∑ k ∈ Finset.range 4, (Complex.I ^ (t % 4)) ^ k) / 4 * coeff n f := by
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hpow : Complex.I ^ (k * a) * (Complex.I ^ k) ^ n = (Complex.I ^ (t % 4)) ^ k := by
      rw [← pow_mul, ← pow_add, ← mul_add, mul_comm, pow_mul, hIpow t]
    calc Complex.I ^ (k * a) / 4 * ((Complex.I ^ k) ^ n * coeff n f)
        = (Complex.I ^ (k * a) * (Complex.I ^ k) ^ n) / 4 * coeff n f := by ring
      _ = (Complex.I ^ (t % 4)) ^ k / 4 * coeff n f := by rw [hpow]
  rw [hsum_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have ht4 : t % 4 < 4 := Nat.mod_lt t (by norm_num)
  have hcase : ∀ m : ℕ, m = t % 4 → m < 4 →
      ((Complex.I ^ m) ^ 0 + (Complex.I ^ m) ^ 1 + (Complex.I ^ m) ^ 2 + (Complex.I ^ m) ^ 3) / 4 *
        coeff n f = if ((n : ℤ) + r) % 4 = 0 then coeff n f else 0 := by
    intro m hm hmlt
    have hcond : ((n : ℤ) + r) % 4 = 0 ↔ m = 0 := by rw [hm]; exact hmod_iff
    interval_cases m
    · simp only [hcond, ↓reduceIte, pow_zero]
      ring
    · simp only [hcond, one_ne_zero, ↓reduceIte, pow_zero, pow_one]
      have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have h3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = (-1) * Complex.I := by rw [h2]
          _ = -Complex.I := by ring
      rw [h2, h3]
      ring
    · simp only [hcond, OfNat.ofNat_ne_zero, ↓reduceIte, Complex.I_sq]
      ring
    · simp only [hcond, OfNat.ofNat_ne_zero, ↓reduceIte]
      have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have h3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = (-1) * Complex.I := by rw [h2]
          _ = -Complex.I := by ring
      rw [h3]
      have hneg : (-Complex.I) ^ 2 = -1 := by
        calc (-Complex.I) ^ 2 = Complex.I ^ 2 := by ring
          _ = -1 := h2
      have hneg3 : (-Complex.I) ^ 3 = Complex.I := by
        calc (-Complex.I) ^ 3 = (-Complex.I) ^ 2 * (-Complex.I) := by ring
          _ = (-1) * (-Complex.I) := by rw [hneg]
          _ = Complex.I := by ring
      rw [pow_zero, pow_one, hneg, hneg3]
      ring
  exact hcase (t % 4) rfl ht4
