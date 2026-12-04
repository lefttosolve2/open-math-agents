import OMAReductions.R_oeis_a354399_R1
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-!
The formal derivative of `tanh` gives an induction showing that its coefficients
have 2-adic norm at most one. In degree `2 * k`, scaling the exponential
coefficient by `k!` leaves a leading term of one and lower terms of norm
strictly below one.
-/

open PowerSeries Finset OMA.S_oeis_a354399

private noncomputable abbrev t : PowerSeries ℚ := sinhS * coshS⁻¹

private theorem derivative_sinhS : derivative ℚ sinhS = coshS := by
  ext n
  rw [coeff_derivative]
  simp only [sinhS, coshS, coeff_mk, Nat.odd_add_one, Nat.not_odd_iff_even, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  split_ifs <;> simp [hn]

private theorem derivative_coshS : derivative ℚ coshS = sinhS := by
  ext n
  rw [coeff_derivative]
  simp only [sinhS, coshS, coeff_mk, Nat.even_add_one, Nat.not_even_iff_odd, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  split_ifs <;> simp [hn]

private theorem derivative_t : derivative ℚ t = 1 - t ^ 2 := by
  have hc : constantCoeff coshS = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [coshS]
  have h : coshS * coshS⁻¹ = 1 := coshS.mul_inv_cancel (by
    change PowerSeries.constantCoeff coshS ≠ 0
    rw [hc]
    norm_num)
  change derivative ℚ (sinhS * coshS⁻¹) = 1 - (sinhS * coshS⁻¹) ^ 2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_inv', derivative_sinhS, derivative_coshS]
  calc
    _ = coshS * coshS⁻¹ - (sinhS * coshS⁻¹) ^ 2 := by ring
    _ = _ := by rw [h]

private theorem t_zero : coeff 0 t = 0 := by
  have hs : constantCoeff sinhS = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [sinhS]
  rw [coeff_zero_eq_constantCoeff_apply, t, map_mul, hs, zero_mul]

private theorem t_recurrence (n : ℕ) :
    coeff (n + 1) t * ((n + 1 : ℕ) : ℚ) = coeff n (1 - t ^ 2) := by
  rw [← derivative_t, coeff_derivative, Nat.cast_add_one]

private theorem t_one : coeff 1 t = 1 := by
  have h := t_recurrence 0
  rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_one, map_pow,
    ← coeff_zero_eq_constantCoeff_apply t, t_zero] at h
  simpa using h

private theorem t_even (n : ℕ) : Even n → coeff n t = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    cases n with
    | zero => exact t_zero
    | succ n =>
      have hn0 : n ≠ 0 := by
        intro hz
        subst n
        norm_num at hn
      have hsq : coeff n (t ^ 2) = 0 := by
        rw [pow_two, coeff_mul]
        apply Finset.sum_eq_zero
        intro ij hij
        have hs := HasAntidiagonal.mem_antidiagonal.mp hij
        by_cases hi : Even ij.1
        · rw [ih ij.1 (by omega) hi, zero_mul]
        · have hj : Even ij.2 := by
            rw [Nat.even_iff] at hi hn ⊢
            omega
          rw [ih ij.2 (by omega) hj, mul_zero]
      have he := t_recurrence n
      rw [map_sub, coeff_one, if_neg hn0, hsq, sub_zero] at he
      exact (mul_eq_zero.mp he).resolve_right (by positivity)

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem t_norm (n : ℕ) : padicNorm 2 (coeff n t) ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : Even n
    · simp [t_even n hn]
    · cases n with
      | zero => exact (hn (by simp)).elim
      | succ n =>
        have hnorm : padicNorm 2 ((n + 1 : ℕ) : ℚ) = 1 :=
          (padicNorm.nat_eq_one_iff (p := 2) _).mpr (by simpa only [← even_iff_two_dvd] using hn)
        have hsq : padicNorm 2 (coeff n (t ^ 2)) ≤ 1 := by
          rw [pow_two, coeff_mul]
          refine padicNorm.sum_le' ?_ (by norm_num)
          intro ij hij
          have hs := HasAntidiagonal.mem_antidiagonal.mp hij
          rw [padicNorm.mul]
          exact mul_le_one₀ (ih ij.1 (by omega)) (padicNorm.nonneg (p := 2) _) (ih ij.2 (by omega))
        have hc : padicNorm 2 (coeff n (1 : PowerSeries ℚ)) ≤ 1 := by
          rw [coeff_one]
          split_ifs <;> simp
        have h := (padicNorm.sub (p := 2) (q := coeff n (1 : PowerSeries ℚ))
          (r := coeff n (t ^ 2))).trans (max_le hc hsq)
        rw [← map_sub, ← t_recurrence, padicNorm.mul, hnorm, mul_one] at h
        exact h

private noncomputable def u : PowerSeries ℚ := PowerSeries.mk fun n => coeff (n + 1) t

private theorem u_zero : coeff 0 u = 1 := by simpa [u] using t_one

private theorem u_one : coeff 1 u = 0 := by simpa [u] using t_even 2 (by decide)

private theorem g_eq : g = X ^ 2 * u := by
  ext n
  cases n with
  | zero => simp [g, coeff_X_pow_mul']
  | succ n =>
    cases n with
    | zero => simp [g, coeff_X_pow_mul', t_zero]
    | succ n =>
      change coeff (n + 1 + 1) (X * t) = coeff (n + 2) (X ^ 2 * u)
      rw [coeff_succ_X_mul, coeff_X_pow_mul, u, coeff_mk]

private theorem coeff_one_norm (n : ℕ) : padicNorm 2 (coeff n (1 : PowerSeries ℚ)) ≤ 1 := by
  rw [coeff_one]
  split_ifs <;> simp

private theorem u_pow_norm (m n : ℕ) : padicNorm 2 (coeff n (u ^ m)) ≤ 1 := by
  induction m generalizing n with
  | zero => simpa only [pow_zero] using coeff_one_norm n
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    refine padicNorm.sum_le' (fun ij hij => ?_) (by norm_num)
    rw [padicNorm.mul]
    exact mul_le_one₀ (ih ij.1) (padicNorm.nonneg _) (by simpa [u] using t_norm (ij.2 + 1))

private theorem u_pow_zero (m : ℕ) : coeff 0 (u ^ m) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply u, u_zero, one_pow]

private theorem u_pow_one (m : ℕ) : coeff 1 (u ^ m) = 0 := by
  induction m with
  | zero => simp [coeff_one]
  | succ m ih =>
    rw [pow_succ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, u_pow_zero, u_one, ih]

private theorem u_pow_two (m : ℕ) : coeff 2 (u ^ m) = (m : ℚ) * coeff 2 u := by
  induction m with
  | zero => simp [coeff_one]
  | succ m ih =>
    rw [pow_succ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h0 : constantCoeff u = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, u_zero]
    norm_num [Finset.sum_range_succ, u_pow_zero, u_one, u_pow_one, h0, ih]
    ring

private theorem g_pow_coeff (m k : ℕ) :
    coeff (2 * k) (g ^ m) =
      if 2 * m ≤ 2 * k then coeff (2 * k - 2 * m) (u ^ m) else 0 := by
  rw [g_eq, mul_pow, ← pow_mul, coeff_X_pow_mul']

private theorem factorial_ratio {m k r : ℕ} (hr : k.factorial = m.factorial * r) :
    (k.factorial : ℚ) / (m.factorial : ℚ) = (r : ℚ) := by
  apply (div_eq_iff (by positivity)).mpr
  exact_mod_cast hr.trans (mul_comm _ _)

private theorem ratio_norm_le {m k : ℕ} (hm : m ≤ k) :
    padicNorm 2 ((k.factorial : ℚ) / (m.factorial : ℚ)) ≤ 1 := by
  obtain ⟨r, hr⟩ := Nat.factorial_dvd_factorial hm
  rw [factorial_ratio hr]
  exact padicNorm.of_nat r

private theorem ratio_norm_lt {m j k : ℕ} (hmj : m < j) (hjk : j ≤ k) (hj : 2 ∣ j) :
    padicNorm 2 ((k.factorial : ℚ) / (m.factorial : ℚ)) < 1 := by
  have hd : m.factorial * 2 ∣ (j - 1).factorial * j :=
    mul_dvd_mul (Nat.factorial_dvd_factorial (by omega)) hj
  have he : (j - 1).factorial * j = j.factorial := by
    conv_rhs => rw [show j = (j - 1) + 1 by omega, Nat.factorial_succ]
    rw [mul_comm, show j - 1 + 1 = j by omega]
  rw [he] at hd
  obtain ⟨r, hr⟩ := hd.trans (Nat.factorial_dvd_factorial hjk)
  rw [mul_assoc] at hr
  rw [factorial_ratio hr]
  exact (padicNorm.nat_lt_one_iff _).mpr (dvd_mul_right 2 r)

private theorem lower_term_lt {m k : ℕ} (hm : m < k) :
    padicNorm 2 (((k.factorial : ℚ) / (m.factorial : ℚ)) * coeff (2 * k) (g ^ m)) < 1 := by
  have hcoeff : padicNorm 2 (coeff (2 * k) (g ^ m)) ≤ 1 := by
    rw [g_pow_coeff, if_pos (by omega)]
    exact u_pow_norm _ _
  have aux : ∀ j, m < j → j ≤ k → Even j →
      padicNorm 2 (((k.factorial : ℚ) / (m.factorial : ℚ)) * coeff (2 * k) (g ^ m)) < 1 := by
    intro j hmj hjk hj
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _) hcoeff).trans_lt
      (ratio_norm_lt hmj hjk hj.two_dvd)
  by_cases hk : Even k
  · exact aux k hm le_rfl hk
  · have hk' : Even (k - 1) := by
      rw [Nat.even_iff] at hk ⊢
      omega
    by_cases he : m + 1 = k
    · have hm' : Even m := by
        rwa [show m = k - 1 by omega]
      have hh : padicNorm 2 (coeff (2 * k) (g ^ m)) < 1 := by
        rw [g_pow_coeff, if_pos (by omega), show 2 * k - 2 * m = 2 by omega, u_pow_two, padicNorm.mul]
        exact (mul_le_of_le_one_right (padicNorm.nonneg _) (by simpa [u] using t_norm 3)).trans_lt
          ((padicNorm.nat_lt_one_iff _).mpr hm'.two_dvd)
      rw [padicNorm.mul]
      exact (mul_le_of_le_one_left (padicNorm.nonneg _) (ratio_norm_le hm.le)).trans_lt hh
    · exact aux (k - 1) (by omega) (by omega) hk'

private theorem scale_sum (k : ℕ) :
    (k.factorial : ℚ) * (∑ m ∈ Finset.range (2 * k + 1), coeff (2 * k) (g ^ m) / (m.factorial : ℚ)) =
      1 + ∑ m ∈ Finset.range k, ((k.factorial : ℚ) / (m.factorial : ℚ)) * coeff (2 * k) (g ^ m) := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ m ∈ Finset.range (2 * k + 1), ((k.factorial : ℚ) / (m.factorial : ℚ)) * coeff (2 * k) (g ^ m) := by
      apply Finset.sum_congr rfl
      intro m hm
      ring
    _ = ∑ m ∈ Finset.range (k + 1), ((k.factorial : ℚ) / (m.factorial : ℚ)) * coeff (2 * k) (g ^ m) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro m _ hm
      rw [Finset.mem_range] at hm
      rw [g_pow_coeff, if_neg (by omega), mul_zero]
    _ = _ := by
      rw [Finset.sum_range_succ, g_pow_coeff, if_pos le_rfl, Nat.sub_self, u_pow_zero]
      have hn : (k.factorial : ℚ) ≠ 0 := by positivity
      simp [hn, add_comm]

theorem OMA.solution : OMA.R_oeis_a354399_R1.H1 := by
  intro k hk
  unfold A009273 at hk
  have hz : (∑ m ∈ Finset.range (2 * k + 1), coeff (2 * k) (g ^ m) / (m.factorial : ℚ)) = 0 :=
    (mul_eq_zero.mp hk).resolve_left (by positivity)
  have he := scale_sum k
  rw [hz, mul_zero] at he
  have hneg : (∑ m ∈ Finset.range k, ((k.factorial : ℚ) / (m.factorial : ℚ)) * coeff (2 * k) (g ^ m)) = -1 := by
    linarith
  have hsmall : padicNorm 2 (∑ m ∈ Finset.range k,
      ((k.factorial : ℚ) / (m.factorial : ℚ)) * coeff (2 * k) (g ^ m)) < 1 :=
    padicNorm.sum_lt' (fun m hm => lower_term_lt (Finset.mem_range.mp hm)) (by norm_num)
  rw [hneg, padicNorm.neg, padicNorm.one] at hsmall
  exact (lt_irrefl _ hsmall)
