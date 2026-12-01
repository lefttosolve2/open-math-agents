import OMAStatements.S_oeis_a389862

open OMA.S_oeis_a389862

theorem OMA.solution : type_of% @OMA.S_oeis_a389862.main := by
  intro hbun b s c hb hcube hc hloc M
  set A : ℤ := ((b : ℤ) + 1) ^ 2
  set B : ℤ := 3 * s * ((b : ℤ) + 1)
  set C : ℤ := 3 * s ^ 2
  have hb1 : (0 : ℤ) < (b : ℤ) + 1 := by omega
  have hA : (0 : ℤ) < A := by positivity
  have hidZ : ∀ x : ℤ, ((b : ℤ) + 1) * cubic A B C c x =
      (((b : ℤ) + 1) * x + s) ^ 3 - (sopfr b : ℤ) := by
    intro x
    simp only [cubic, A, B, C]
    linear_combination -hc
  have hnoRat : ∀ x : ℚ, cubic (A : ℚ) (B : ℚ) (C : ℚ) (c : ℚ) x ≠ 0 := by
    intro x hx
    have hcq : (s : ℚ) ^ 3 - (sopfr b : ℚ) = ((b : ℚ) + 1) * (c : ℚ) := by
      exact_mod_cast hc
    set q : ℚ := ((b : ℚ) + 1) * x + (s : ℚ)
    have hq3 : q ^ 3 = (sopfr b : ℚ) := by
      have h1 : ((b : ℚ) + 1) * cubic (A : ℚ) (B : ℚ) (C : ℚ) (c : ℚ) x =
          q ^ 3 - (sopfr b : ℚ) := by
        simp only [cubic, q, A, B, C]
        push_cast
        linear_combination -hcq
      rw [hx, mul_zero] at h1
      linarith
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hnum_q : (q.num : ℚ) ^ 3 = (sopfr b : ℚ) * (q.den : ℚ) ^ 3 := by
      have hnd := q.num_div_den
      rw [← hnd, div_pow, div_eq_iff (pow_ne_zero 3 hden_ne)] at hq3
      exact hq3
    have hnum_z : q.num ^ 3 = (sopfr b : ℤ) * (q.den : ℤ) ^ 3 := by
      exact_mod_cast hnum_q
    have hdvd_z : (q.den : ℤ) ∣ q.num ^ 3 := by
      refine ⟨(sopfr b : ℤ) * (q.den : ℤ) ^ 2, ?_⟩
      linarith
    have hdvd_n : q.den ∣ q.num.natAbs ^ 3 := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_z
      simpa [Int.natAbs_pow] using h1
    have hcop : Nat.Coprime q.den (q.num.natAbs ^ 3) := q.reduced.symm.pow_right 3
    have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_n))
    rw [hden1] at hnum_z
    simp only [Nat.cast_one, one_pow, mul_one] at hnum_z
    exact hcube q.num hnum_z
  set N : ℕ := M + sopfr b + s.natAbs + 2
  obtain ⟨t, p, htN, hp, htp⟩ := hbun A B C c hA hnoRat hloc N
  have hMp : M ≤ p := by
    set y : ℤ := ((b : ℤ) + 1) * (t : ℤ) + s
    have hge1 : (s.natAbs : ℤ) + s ≥ 0 := by omega
    have hy : ((b : ℤ) + 1) * (M : ℤ) + (sopfr b : ℤ) ≤ y := by
      have ht_z : (M : ℤ) + (sopfr b : ℤ) + (s.natAbs : ℤ) + 2 ≤ (t : ℤ) := by
        exact_mod_cast htN
      nlinarith
    have hy0 : (1 : ℤ) ≤ y := by
      have : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg M
      have : (0 : ℤ) ≤ (sopfr b : ℤ) := Nat.cast_nonneg (sopfr b)
      have ht_z : (M : ℤ) + (sopfr b : ℤ) + (s.natAbs : ℤ) + 2 ≤ (t : ℤ) := by
        exact_mod_cast htN
      nlinarith
    have hy2 : (1 : ℤ) ≤ y ^ 2 := by nlinarith
    have hy3 : y ≤ y ^ 3 := by
      calc y = y * 1 := (mul_one y).symm
        _ ≤ y * y ^ 2 := mul_le_mul_of_nonneg_left hy2 (by linarith)
        _ = y ^ 3 := by ring
    have hbm : ((b : ℤ) + 1) * (M : ℤ) ≤ ((b : ℤ) + 1) * (p : ℤ) := by
      have hid := hidZ (t : ℤ)
      rw [htp] at hid
      linarith
    have hMpZ : (M : ℤ) ≤ (p : ℤ) := by nlinarith
    exact_mod_cast hMpZ
  refine ⟨p, hMp, hp, ((b : ℤ) + 1) * (t : ℤ) + s, ?_⟩
  have hsop : sopfr (b * p) = sopfr b + p := by
    unfold sopfr
    have hperm := Nat.perm_primeFactorsList_mul hb.ne' hp.ne_zero
    rw [hperm.sum_eq, List.sum_append, Nat.primeFactorsList_prime hp]
    simp
  rw [hsop]
  push_cast
  have hid := hidZ (t : ℤ)
  rw [htp] at hid
  linarith
