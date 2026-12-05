import OMAStatements.S_mo_338236

namespace OMA.P_mo_338236

lemma prime_nth (j : ℕ) : (Nat.nth Nat.Prime j).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j

lemma nth_prime_le_two_pow (j : ℕ) : Nat.nth Nat.Prime j ≤ 2 ^ (j + 1) := by
  induction j with
  | zero =>
    rw [Nat.nth_prime_zero_eq_two]
    norm_num
  | succ j ih =>
    have hp : (Nat.nth Nat.Prime j).Prime := prime_nth j
    obtain ⟨q, hq_prime, hq_gt, hq_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime j) (by linarith [hp.two_le])
    have hcount_j : Nat.count Nat.Prime (Nat.nth Nat.Prime j) = j :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime j
    have hcount_lt : Nat.count Nat.Prime (Nat.nth Nat.Prime j) < Nat.count Nat.Prime q := by
      have h1 : Nat.count Nat.Prime (Nat.nth Nat.Prime j) ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime j) := le_rfl
      have hmono := Nat.count_monotone Nat.Prime (Nat.succ_le_of_lt hq_gt)
      rw [Nat.count_succ, if_pos hp] at hmono
      omega
    have hle_count : j + 1 ≤ Nat.count Nat.Prime q := by omega
    have hnth_le : Nat.nth Nat.Prime (j + 1) ≤ q := by
      have hmono := Nat.nth_monotone Nat.infinite_setOfPred_prime hle_count
      rwa [Nat.nth_count hq_prime] at hmono
    calc
      Nat.nth Nat.Prime (j + 1) ≤ q := hnth_le
      _ ≤ 2 * Nat.nth Nat.Prime j := hq_le
      _ ≤ 2 * 2 ^ (j + 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (j + 2) := by ring

lemma one_div_nth_prime_le (j : ℕ) :
    (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ) ≤
      ‖(-1 : ℝ) ^ (j + 2) * ((j + 2 : ℕ) : ℝ) *
        ((Nat.nth Nat.Prime j : ℝ) ^ (-((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)))‖ := by
  have hp : (Nat.nth Nat.Prime j).Prime := prime_nth j
  have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime j : ℝ) := by exact_mod_cast hp.pos
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hj2_nonneg : (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by positivity
  have hnorm :
      ‖(-1 : ℝ) ^ (j + 2) * ((j + 2 : ℕ) : ℝ) *
        ((Nat.nth Nat.Prime j : ℝ) ^ (-((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)))‖ =
      ((j + 2 : ℕ) : ℝ) *
        ((Nat.nth Nat.Prime j : ℝ) ^ (-((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) := by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg hj2_nonneg,
      Real.norm_of_nonneg (Real.rpow_nonneg hp_pos.le _)]
  rw [hnorm]
  have hroot_le : (Nat.nth Nat.Prime j : ℝ) ^ ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ 2 := by
    have hle : (Nat.nth Nat.Prime j : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      exact_mod_cast nth_prime_le_two_pow j
    calc
      (Nat.nth Nat.Prime j : ℝ) ^ ((1 : ℝ) / ((j + 1 : ℕ) : ℝ))
          ≤ ((2 : ℝ) ^ (j + 1)) ^ ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow hp_pos.le hle (by positivity)
      _ = (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ (1 : ℝ) := by
            congr 1
            field_simp
      _ = 2 := Real.rpow_one 2
  have hexp :
      ((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) = 1 + (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  have hpow_le :
      (Nat.nth Nat.Prime j : ℝ) ^ (((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤
        2 * (Nat.nth Nat.Prime j : ℝ) := by
    rw [hexp, Real.rpow_add hp_pos, Real.rpow_one]
    nlinarith
  have hpow_pos :
      0 < (Nat.nth Nat.Prime j : ℝ) ^ (((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos hp_pos _
  have hneg_ge :
      (1 : ℝ) / (2 * (Nat.nth Nat.Prime j : ℝ)) ≤
        (Nat.nth Nat.Prime j : ℝ) ^ (-((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
    rw [show -((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) =
        -(((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) by ring,
      Real.rpow_neg hp_pos.le, one_div]
    exact inv_anti₀ hpow_pos hpow_le
  have hj2_ge : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  calc
    (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ)
        = 2 * ((1 : ℝ) / (2 * (Nat.nth Nat.Prime j : ℝ))) := by
          field_simp
    _ ≤ ((j + 2 : ℕ) : ℝ) *
          ((Nat.nth Nat.Prime j : ℝ) ^ (-((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) := by
          exact mul_le_mul hj2_ge hneg_ge (by positivity) hj2_nonneg

noncomputable def primeEquiv : ℕ ≃ Nat.Primes where
  toFun j := ⟨Nat.nth Nat.Prime j, prime_nth j⟩
  invFun p := Nat.count Nat.Prime p.1
  left_inv j := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime j
  right_inv p := Subtype.ext (Nat.nth_count p.2)

end OMA.P_mo_338236

open OMA.P_mo_338236 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338236.main) := by
  intro h
  have hs : Summable (fun j : ℕ =>
      (-1 : ℝ) ^ (j + 2) * ((j + 2 : ℕ) : ℝ) *
        ((Nat.nth Nat.Prime j : ℝ) ^ (-((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)))) :=
    h.2
  have hnorm : Summable (fun j : ℕ =>
      ‖(-1 : ℝ) ^ (j + 2) * ((j + 2 : ℕ) : ℝ) *
        ((Nat.nth Nat.Prime j : ℝ) ^ (-((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)))‖) :=
    hs.norm
  have hrec : Summable (fun j : ℕ => (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ)) :=
    hnorm.of_nonneg_of_le (fun j => by positivity) one_div_nth_prime_le
  have hprimes : Summable (fun p : Nat.Primes => (1 / (p : ℝ))) :=
    (primeEquiv.summable_iff (f := fun p : Nat.Primes => (1 / (p : ℝ)))).mp hrec
  exact Nat.Primes.not_summable_one_div hprimes
