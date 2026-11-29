import OMAStatements.S_oeis_a005377

/-!
# Disproof of oeis-a005377

We disprove Plouffe's conjectured generating function for OEIS A005377 by comparing the
coefficient of `X ^ 30` on both sides: the left-hand side gives `a 31 = 49`, while the
right-hand side gives `48`.
-/

namespace OMA.S_oeis_a005377_disproof

open OMA.S_oeis_a005377 PowerSeries

private lemma sum_four_pow_lt (k : ℕ) : ∑ d ∈ Finset.range k, (4 : ℚ) ^ d < (4 : ℚ) ^ k := by
  have h : 3 * ∑ d ∈ Finset.range k, (4 : ℚ) ^ d = (4 : ℚ) ^ k - 1 := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hnn : 0 ≤ ∑ d ∈ Finset.range k, (4 : ℚ) ^ d :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith

private lemma N_four_pos {k : ℕ} (hk : 0 < k) : 0 < N 4 k := by
  unfold N
  have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  refine mul_pos (one_div_pos.mpr hk_pos) ?_
  have hk_mem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_refl k, hk.ne'⟩
  rw [← Finset.add_sum_erase _ _ hk_mem, Nat.div_self hk]
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul]
  have h1 : -(∑ d ∈ k.divisors.erase k, (4 : ℚ) ^ d) ≤
      ∑ d ∈ k.divisors.erase k, (ArithmeticFunction.moebius (k / d) : ℚ) * (4 : ℚ) ^ d := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    have hmob : (-1 : ℚ) ≤ (ArithmeticFunction.moebius (k / d) : ℚ) := by
      have hge : (-1 : ℤ) ≤ ArithmeticFunction.moebius (k / d) := by
        by_cases hsf : Squarefree (k / d)
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
          rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors (k / d)) with h | h <;> omega
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
          norm_num
      exact_mod_cast hge
    nlinarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 4) d]
  have h2 : ∑ d ∈ k.divisors.erase k, (4 : ℚ) ^ d ≤ ∑ d ∈ Finset.range k, (4 : ℚ) ^ d := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro d hd
    rw [Finset.mem_erase, Nat.mem_divisors] at hd
    exact Finset.mem_range.mpr (lt_of_le_of_ne (Nat.le_of_dvd hk hd.2.1) hd.1)
  linarith [sum_four_pow_lt k]

private lemma M_four_mono {a b : ℕ} (hab : a ≤ b) : M 4 a ≤ M 4 b := by
  unfold M
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab) ?_
  intro k hk _
  exact (N_four_pos (Finset.mem_Icc.mp hk).1).le

private lemma N_four_1 : N 4 1 = 4 := by
  unfold N
  have : (1 : ℕ).divisors = {1} := by decide
  rw [this]
  norm_num

private lemma N_four_2 : N 4 2 = 6 := by
  unfold N
  have : (2 : ℕ).divisors = {1, 2} := by decide
  rw [this, Finset.sum_pair (by decide)]
  have h2 : ArithmeticFunction.moebius 2 = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  norm_num [h2]

private lemma N_four_3 : N 4 3 = 20 := by
  unfold N
  have : (3 : ℕ).divisors = {1, 3} := by decide
  rw [this, Finset.sum_pair (by decide)]
  have h3 : ArithmeticFunction.moebius 3 = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  norm_num [h3]

private lemma N_four_4 : N 4 4 = 60 := by
  unfold N
  have : (4 : ℕ).divisors = {1, 2, 4} := by decide
  rw [this]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  have h2 : ArithmeticFunction.moebius 2 = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  have h4 : ArithmeticFunction.moebius 4 = 0 := by
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
    intro hsf
    have := hsf 2 (by norm_num : 2 * 2 ∣ 4)
    norm_num at this
  norm_num [h2, h4]

private lemma M_four_3 : M 4 3 = 30 := by
  unfold M
  have : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [this]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    N_four_1, N_four_2, N_four_3]
  norm_num

private lemma M_four_4 : M 4 4 = 90 := by
  unfold M
  have : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [this]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    N_four_1, N_four_2, N_four_3, N_four_4]
  norm_num

private lemma r_four_31 : r 4 31 = 3 := by
  unfold r
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [M_four_3]; norm_num
  · intro m hm _ hM
    have h4 : M 4 4 ≤ M 4 m := M_four_mono hm
    rw [M_four_4] at h4
    norm_num at hM
    linarith

private lemma a_31 : a 31 = 49 := by
  unfold a
  rw [r_four_31, M_four_3]
  have : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [this]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    N_four_1, N_four_2, N_four_3]
  norm_num

private lemma sq_sub_one_mul_series :
    ((X - 1 : PowerSeries ℚ) ^ 2) * PowerSeries.mk (fun m => (m : ℚ) + 1) = 1 := by
  have hsq : (X - 1 : PowerSeries ℚ) ^ 2 = X ^ 2 - C 2 * X ^ 1 + 1 := by
    simp only [map_ofNat, pow_one]
    ring
  rw [hsq]
  ext n
  cases n with
  | zero =>
    simp [sub_mul, add_mul, mul_assoc]
  | succ n =>
    cases n with
    | zero =>
      simp [sub_mul, add_mul, mul_assoc, PowerSeries.coeff_X_pow_mul']
      ring
    | succ n =>
      simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
        PowerSeries.coeff_one]
      have h1 : 1 ≤ n + 1 + 1 := by omega
      have h2 : 2 ≤ n + 1 + 1 := by omega
      have h0 : n + 1 + 1 ≠ 0 := by omega
      simp only [h1, h2, h0, ↓reduceIte, Nat.add_sub_cancel]
      have hsub : n + 1 + 1 - 2 = n := by omega
      rw [hsub]
      push_cast
      ring

private lemma inv_sq_sub_one :
    ((X - 1 : PowerSeries ℚ) ^ 2)⁻¹ = PowerSeries.mk (fun m => (m : ℚ) + 1) := by
  have hcancel : ((X - 1 : PowerSeries ℚ) ^ 2) * ((X - 1 : PowerSeries ℚ) ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  calc ((X - 1 : PowerSeries ℚ) ^ 2)⁻¹
      = 1 * ((X - 1 : PowerSeries ℚ) ^ 2)⁻¹ := (one_mul _).symm
    _ = (PowerSeries.mk (fun m => (m : ℚ) + 1) * (X - 1 : PowerSeries ℚ) ^ 2) *
          ((X - 1 : PowerSeries ℚ) ^ 2)⁻¹ := by
        rw [mul_comm (PowerSeries.mk (fun m => (m : ℚ) + 1)), sq_sub_one_mul_series]
    _ = PowerSeries.mk (fun m => (m : ℚ) + 1) *
          ((X - 1 : PowerSeries ℚ) ^ 2 * ((X - 1 : PowerSeries ℚ) ^ 2)⁻¹) := by rw [mul_assoc]
    _ = PowerSeries.mk (fun m => (m : ℚ) + 1) := by rw [hcancel, mul_one]

end OMA.S_oeis_a005377_disproof

open OMA.S_oeis_a005377 OMA.S_oeis_a005377_disproof PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005377.main) := fun h => by
  have h30 := congrArg (PowerSeries.coeff 30) h
  rw [PowerSeries.coeff_mk, a_31, inv_sq_sub_one] at h30
  have hpoly : (X ^ 4 * (X ^ 2 + 1) * (X ^ 4 - X ^ 2 + 1) : PowerSeries ℚ) = X ^ 4 + X ^ 10 := by
    ring
  rw [hpoly, add_mul, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul'] at h30
  norm_num at h30
