import OMAStatements.S_arxiv_1903_03869
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03869.main := by
  intro f r
  ext n
  simp only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  set t := (r % 4).toNat with ht_def
  have ht : (t : ℤ) = r % 4 := Int.toNat_of_nonneg (Int.emod_nonneg r (by norm_num))
  have hcond : ((n:ℤ) + r) % 4 = 0 ↔ (n % 4 + t) % 4 = 0 := by omega
  simp only [hcond]
  have key : ∀ k : ℕ, Complex.I ^ (k * t) / 4 * ((Complex.I ^ k) ^ n * PowerSeries.coeff n f) =
      (Complex.I ^ ((n % 4 + t) % 4)) ^ k / 4 * PowerSeries.coeff n f := by
    intro k
    have h1 : Complex.I ^ (k * t) * (Complex.I ^ k) ^ n = (Complex.I ^ (t + n)) ^ k := by
      rw [← pow_mul, ← pow_add, ← pow_mul]; ring_nf
    have h2 : Complex.I ^ (t + n) = Complex.I ^ ((n % 4 + t) % 4) := by
      rw [pow_eq_pow_mod (t + n) hI4]; congr 1; omega
    rw [← h2, ← h1]; ring
  rw [Finset.sum_congr rfl (fun k _ => key k)]
  have hm : (n % 4 + t) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize (n % 4 + t) % 4 = m at hm ⊢
  interval_cases m <;> simp [Finset.sum_range_succ, pow_succ, Complex.I_mul_I] <;> ring
