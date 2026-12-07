import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1

/-!
# Finite-Interval Robin Inequality (`5040 < n < 131072`, `4 ≤ ω(n)`)

Proves `∀ n, 5040 < n → n < 131072 → 4 ≤ n.primeFactors.card → (σ 1 n : ℝ) < exp γ * n * log (log n)`:
1. Sharp lower bound `178 / 100 < exp γ` via the telescoping Euler-Maclaurin inequality
   `harmonic N - log (N + 1) + 1 / (2 * (N + 2)) ≤ γ` at `N = 30`.
2. Five-interval rational lower bounds on `exp γ * log (log n)`:
   - `[5041, 10079]`: `381 / 100`
   - `[10080, 25199]`: `394 / 100`
   - `[25200, 55439]`: `410 / 100`
   - `[55440, 110879]`: `425 / 100`
   - `[110880, 131071]`: `430 / 100`
3. Prime-factor Euler-product pruning shows `σ 1 n / n < 381 / 100` for every `n < 131072`
   not divisible by `60`, `84`, or `210`.
4. Exact multiplicative divisor-sum evaluator `fastSigma` over the 15 primes `≤ 47`
   certifies all multiples of `60`, `84`, and `210` in `(5040, 131072)` via binary-tree reduction.
-/

namespace OMA_Robin_FiniteInterval

open Real Finset Filter
open scoped Topology ArithmeticFunction.sigma

section GammaAndLogBounds

/-- For `k ≥ 1`, `log (k + 1) - log k ≤ 1 / k - (1 / (2 * (k + 1)) - 1 / (2 * (k + 2)))`. -/
private lemma log_step_le_inv_sub_corr (k : ℕ) (hk : 1 ≤ k) :
    log ((k : ℝ) + 1) - log (k : ℝ) ≤
      1 / (k : ℝ) - (1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2))) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
  let x : ℝ := 1 / (k : ℝ) - (1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2)))
  have hx_eq : x = 1 / (k : ℝ) - 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    dsimp only [x]; field_simp [hk_pos.ne', hk1_pos.ne', hk2_pos.ne']; ring
  have hx_gt : 1 / ((k : ℝ) + 1) < x := by
    rw [hx_eq]
    have h0 : 0 < 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) - 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      have h1 : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) - 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) =
          ((k : ℝ) + 4) / (2 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        field_simp [hk_pos.ne', hk1_pos.ne', hk2_pos.ne']; ring
      rw [h1]; positivity
    linarith
  have hx_nonneg : 0 ≤ x := le_of_lt (lt_trans (by positivity) hx_gt)
  have hsq : 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) < x ^ 2 := by
    have h1 : 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) < (1 / ((k : ℝ) + 1)) ^ 2 := by
      rw [div_pow, one_pow, sq, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : (1 / ((k : ℝ) + 1)) ^ 2 < x ^ 2 :=
      pow_lt_pow_left₀ hx_gt (by positivity) (by decide)
    exact lt_trans h1 h2
  have hexp_ge : 1 + x + x ^ 2 / 2 ≤ exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx_nonneg 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hrat_lt : ((k : ℝ) + 1) / (k : ℝ) < exp x := by
    have h1 : ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by field_simp [hk_pos.ne']
    rw [h1]
    have h2 : 1 + 1 / (k : ℝ) < 1 + x + x ^ 2 / 2 := by
      have hdiv : 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) = (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) / 2 := by
        field_simp [hk1_pos.ne', hk2_pos.ne']
      linarith [hx_eq, hsq, hdiv]
    exact lt_of_lt_of_le h2 hexp_ge
  rw [← log_div hk1_pos.ne' hk_pos.ne']
  exact ((log_lt_iff_lt_exp (div_pos hk1_pos hk_pos)).mpr hrat_lt).le

/-- Euler-Maclaurin lower bound: `harmonic N - log (N + 1) + 1 / (2 * (N + 2)) ≤ γ`. -/
private lemma harmonic_sub_log_add_corr_le_gamma (N : ℕ) :
    (harmonic N : ℝ) - log ((N : ℝ) + 1) + 1 / (2 * ((N : ℝ) + 2)) ≤
      eulerMascheroniConstant := by
  have hmono : ∀ M : ℕ, N ≤ M →
      (harmonic N : ℝ) - log ((N : ℝ) + 1) + 1 / (2 * ((N : ℝ) + 2)) ≤
        (harmonic M : ℝ) - log ((M : ℝ) + 1) + 1 / (2 * ((M : ℝ) + 2)) := by
    intro M hNM
    induction M, hNM using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      refine ih.trans ?_
      have hstep := log_step_le_inv_sub_corr (m + 1) (by omega)
      have hH : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + 1 / ((m : ℝ) + 1) := by
        rw [harmonic_succ]
        push_cast
        ring
      have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hm1] at hstep ⊢
      rw [hH]
      have hm2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
      rw [hm2] at hstep ⊢
      linarith
  have htend : Tendsto (fun M : ℕ =>
      (harmonic M : ℝ) - log ((M : ℝ) + 1) + 1 / (2 * ((M : ℝ) + 2))) atTop
      (𝓝 (eulerMascheroniConstant + 0)) := by
    refine (tendsto_eulerMascheroniSeq).add ?_
    have h1 : Tendsto (fun M : ℕ => 2 * ((M : ℝ) + 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    have h2 : Tendsto (fun M : ℕ => (2 * ((M : ℝ) + 2))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa only [one_div] using h2
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, hmono⟩)

/-- Sharp lower bound `178 / 100 < exp eulerMascheroniConstant`. -/
private lemma exp_gamma_gt : (178 : ℝ) / 100 < exp eulerMascheroniConstant := by
  have hγ := harmonic_sub_log_add_corr_le_gamma 30
  have hH30 : (4010612 / 1000000 : ℝ) < (harmonic 30 : ℝ) + 1 / (2 * (((30 : ℕ) : ℝ) + 2)) := by
    have hq : (4010612 / 1000000 : ℚ) < harmonic 30 + 1 / 64 := by
      have : harmonic 30 = 9304682830147 / 2329089562800 := by
        norm_num [harmonic, Finset.sum_range_succ]
      rw [this]
      norm_num
    have hr : ((4010612 / 1000000 : ℚ) : ℝ) < ((harmonic 30 + 1 / 64 : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hr
    norm_num at hr ⊢
  have hlog_le : (4010612 / 1000000 : ℝ) - log 31 < eulerMascheroniConstant := by
    have h30 : ((30 : ℕ) : ℝ) + 1 = 31 := by norm_num
    rw [h30] at hγ
    linarith
  have hexp_lt : exp (4010612 / 1000000 : ℝ) / 31 < exp eulerMascheroniConstant := by
    have h1 := exp_lt_exp.mpr hlog_le
    rwa [exp_sub, exp_log (by norm_num : (0 : ℝ) < 31)] at h1
  have hu : (0 : ℝ) ≤ 10612 / 1000000 := by norm_num
  have hexp4 : (2.7182818283 : ℝ) ^ 4 < exp 4 := by
    rw [show exp (4 : ℝ) = exp 1 ^ 4 by rw [← exp_nat_mul]; norm_num]
    exact pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by decide)
  have hexpu : 1 + (10612 / 1000000 : ℝ) + (10612 / 1000000 : ℝ) ^ 2 / 2 ≤ exp (10612 / 1000000 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hsplit : exp (4010612 / 1000000 : ℝ) = exp 4 * exp (10612 / 1000000 : ℝ) := by
    rw [← exp_add]; norm_num
  have hmul : (2.7182818283 : ℝ) ^ 4 * (1 + 10612 / 1000000 + (10612 / 1000000) ^ 2 / 2) <
      exp (4010612 / 1000000 : ℝ) := by
    rw [hsplit]
    exact mul_lt_mul hexp4 hexpu (by positivity) (exp_pos _).le
  have hnum : (178 : ℝ) / 100 <
      (2.7182818283 : ℝ) ^ 4 * (1 + 10612 / 1000000 + (10612 / 1000000) ^ 2 / 2) / 31 := by norm_num
  linarith [div_lt_div_of_pos_right hmul (by norm_num : (0 : ℝ) < 31)]

private lemma exp_rat_lt {k d : ℕ} {x : ℝ} (hd : d ≠ 0) (hx : 0 ≤ x)
    (test : (2.7182818286 : ℝ) ^ k < x ^ d) : exp ((k : ℝ) / d) < x := by
  by_contra h
  push Not at h
  have hpow := pow_le_pow_left₀ hx h d
  rw [← exp_nat_mul] at hpow
  have ident : (d : ℝ) * ((k : ℝ) / d) = k := by field_simp
  rw [ident, show exp (k : ℝ) = exp 1 ^ k by rw [← exp_nat_mul, mul_one]] at hpow
  have he : exp 1 ≤ 2.7182818286 := exp_one_lt_d9.le
  exact (not_lt_of_ge (hpow.trans (pow_le_pow_left₀ (exp_pos _).le he k))) test

private lemma robin_rhs_gt_of_witness {n lo a b c d : ℕ} {R : ℝ}
    (hlo : lo ≤ n) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hlog : (2.7182818286 : ℝ) ^ c < (lo : ℝ) ^ d)
    (hll : (2.7182818286 : ℝ) ^ a < ((c : ℝ) / d) ^ b)
    (hR : R ≤ (178 : ℝ) / 100 * ((a : ℝ) / b)) :
    R < exp eulerMascheroniConstant * log (log (n : ℝ)) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) / d := by
    by_contra h
    push Not at h
    have h0 : (c : ℝ) / d = 0 := le_antisymm h (by positivity)
    rw [h0, zero_pow hb] at hll
    have : (0 : ℝ) < (2.7182818286 : ℝ) ^ a := by positivity
    linarith
  have hlo_pos : (0 : ℝ) < (lo : ℝ) := by
    by_contra h
    push Not at h
    have h0 : (lo : ℝ) = 0 := le_antisymm h (by positivity)
    rw [h0, zero_pow hd] at hlog
    have : (0 : ℝ) < (2.7182818286 : ℝ) ^ c := by positivity
    linarith
  have hn_ge : (lo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
  have h1 : (c : ℝ) / d < log (n : ℝ) :=
    (lt_log_iff_exp_lt (by linarith)).mpr ((exp_rat_lt hd hlo_pos.le hlog).trans_le hn_ge)
  have h2 : (a : ℝ) / b < log (log (n : ℝ)) :=
    (lt_log_iff_exp_lt (by linarith)).mpr ((exp_rat_lt hb hc_pos.le hll).trans h1)
  have hab_pos : (0 : ℝ) < (a : ℝ) / b := by
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
    exact div_pos ha_pos hb_pos
  have h3 : (178 : ℝ) / 100 * ((a : ℝ) / b) < exp eulerMascheroniConstant * log (log (n : ℝ)) :=
    mul_lt_mul exp_gamma_gt h2.le hab_pos (exp_pos _).le
  linarith

private lemma rhs_5041 {n : ℕ} (hn : 5041 ≤ n) :
    (381 : ℝ) / 100 < exp eulerMascheroniConstant * log (log (n : ℝ)) :=
  robin_rhs_gt_of_witness (lo := 5041) (a := 15) (b := 7) (c := 179) (d := 21) hn
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma rhs_10080 {n : ℕ} (hn : 10080 ≤ n) :
    (394 : ℝ) / 100 < exp eulerMascheroniConstant * log (log (n : ℝ)) :=
  robin_rhs_gt_of_witness (lo := 10080) (a := 31) (b := 14) (c := 46) (d := 5) hn
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma rhs_25200 {n : ℕ} (hn : 25200 ≤ n) :
    (410 : ℝ) / 100 < exp eulerMascheroniConstant * log (log (n : ℝ)) :=
  robin_rhs_gt_of_witness (lo := 25200) (a := 30) (b := 13) (c := 81) (d := 8) hn
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma rhs_55440 {n : ℕ} (hn : 55440 ≤ n) :
    (425 : ℝ) / 100 < exp eulerMascheroniConstant * log (log (n : ℝ)) :=
  robin_rhs_gt_of_witness (lo := 55440) (a := 43) (b := 18) (c := 120) (d := 11) hn
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma rhs_110880 {n : ℕ} (hn : 110880 ≤ n) :
    (430 : ℝ) / 100 < exp eulerMascheroniConstant * log (log (n : ℝ)) :=
  robin_rhs_gt_of_witness (lo := 110880) (a := 17) (b := 7) (c := 23) (d := 2) hn
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

end GammaAndLogBounds

section EulerProductPruning

private noncomputable def eulerFac (n p : ℕ) : ℝ :=
  if p = 2 ∧ ¬ 4 ∣ n then (3 : ℝ) / 2 else (p : ℝ) / ((p : ℝ) - 1)

private lemma eulerFac_ge_one {n p : ℕ} (hp : p.Prime) : 1 ≤ eulerFac n p := by
  dsimp only [eulerFac]
  split_ifs
  · norm_num
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    rw [one_le_div (by linarith)]; linarith

private lemma eulerFac_le_std (n p : ℕ) : eulerFac n p ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  dsimp only [eulerFac]
  split_ifs with h
  · rw [h.1]; norm_num
  · exact le_rfl

private lemma sigma_le_euler_prod {n : ℕ} (hn : n ≠ 0) :
    (σ 1 n : ℝ) ≤ (n : ℝ) * ∏ p ∈ n.primeFactors, eulerFac n p := by
  classical
  have hfac_n : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  have hfac_sig : (σ 1 n : ℝ) =
      ∏ p ∈ n.primeFactors, (∑ i ∈ Finset.range (n.factorization p + 1), (p : ℝ) ^ i) := by
    simp only [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hn,
      Nat.cast_prod, Nat.cast_sum, Nat.cast_pow]
  rw [hfac_sig, ← hfac_n, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun p _ => by positivity) (fun p hp => ?_)
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  dsimp only [eulerFac]
  split_ifs with h2
  · obtain ⟨rfl, hn4⟩ := h2
    have hpos : 0 < n.factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd hpp hn (Nat.dvd_of_mem_primeFactors hp)
    have hlt2 : n.factorization 2 < 2 := by
      by_contra hge
      push Not at hge
      have h4 : 2 ^ 2 ∣ n := (Nat.Prime.pow_dvd_iff_le_factorization hpp hn).mpr hge
      exact hn4 (by simpa using h4)
    have heq1 : n.factorization 2 = 1 := by omega
    rw [heq1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    norm_num
  · rw [← mul_div_assoc, le_div_iff₀ (by linarith), geom_sum_mul, pow_succ]
    linarith

private lemma prod_div_pred_bound {S : Finset ℕ} {B : ℕ} (hB : 2 ≤ B)
    (hS : ∀ p ∈ S, B ≤ p) :
    ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ ((B : ℝ) / ((B : ℝ) - 1)) ^ S.card := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  calc ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))
      ≤ ∏ _p ∈ S, ((B : ℝ) / ((B : ℝ) - 1)) := by
        refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
        · have hp1 : (1 : ℝ) < p := by
            have := hS p hp; exact_mod_cast (by omega : 1 < p)
          positivity
        · have hpB : (B : ℝ) ≤ p := by exact_mod_cast hS p hp
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
    _ = ((B : ℝ) / ((B : ℝ) - 1)) ^ S.card := by simp [div_pow]

private lemma prod_primes_ge_lower {S : Finset ℕ} {B : ℕ} (hS : ∀ p ∈ S, B ≤ p) :
    B ^ S.card ≤ ∏ p ∈ S, p := by
  calc B ^ S.card = ∏ _p ∈ S, B := by simp
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' hS

private lemma tail_euler_bound {n B k : ℕ} {R : Finset ℕ}
    (hB3 : 3 ≤ B) (hRB : ∀ p ∈ R, B ≤ p) (hRk : R.card ≤ k) :
    ∏ p ∈ R, eulerFac n p ≤ ((B : ℝ) / ((B : ℝ) - 1)) ^ k := by
  have h1 : ∏ p ∈ R, eulerFac n p = ∏ p ∈ R, ((p : ℝ) / ((p : ℝ) - 1)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : p ≠ 2 := by have := hRB p hp; omega
    simp [eulerFac, hp2]
  rw [h1]
  have h2 := prod_div_pred_bound (by omega : 2 ≤ B) hRB
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) / ((B : ℝ) - 1) := by
    have : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
    rw [one_le_div (by linarith)]; linarith
  exact h2.trans (pow_le_pow_right₀ hB_ge1 hRk)

private lemma real_prod_le_prod_of_subset {s t : Finset ℕ} {g : ℕ → ℝ} (h : s ⊆ t)
    (hg : ∀ x ∈ t, 1 ≤ g x) : ∏ x ∈ s, g x ≤ ∏ x ∈ t, g x := by
  classical
  rw [← Finset.union_sdiff_of_subset h, Finset.prod_union disjoint_sdiff_self_right]
  have hs : 0 ≤ ∏ x ∈ s, g x := Finset.prod_nonneg fun x hx => by linarith [hg x (h hx)]
  have hd : 1 ≤ ∏ x ∈ t \ s, g x := Finset.one_le_prod fun x hx => hg x (Finset.mem_sdiff.mp hx).1
  nlinarith

private lemma prod_inter_std_le {n : ℕ} {A S : Finset ℕ} (hsub : n.primeFactors ∩ A ⊆ S)
    (hS2 : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ n.primeFactors ∩ A, eulerFac n p ≤ ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
  calc ∏ p ∈ n.primeFactors ∩ A, eulerFac n p
      ≤ ∏ p ∈ n.primeFactors ∩ A, ((p : ℝ) / ((p : ℝ) - 1)) :=
        Finset.prod_le_prod (fun p hp => by
          linarith [eulerFac_ge_one (n := n) (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1)])
          (fun p _ => eulerFac_le_std n p)
    _ ≤ ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) :=
        real_prod_le_prod_of_subset hsub (fun p hp => by
          have hp1 : (1 : ℝ) < p := by have := hS2 p hp; exact_mod_cast (by omega : 1 < p)
          rw [one_le_div (by linarith)]; linarith)

private lemma prod_eq_inter_mul_sdiff {M : Type*} [CommMonoid M] (P A : Finset ℕ) (f : ℕ → M) :
    ∏ p ∈ P, f p = (∏ p ∈ P ∩ A, f p) * (∏ p ∈ P \ A, f p) := by
  classical
  rw [mul_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter P A), Finset.sdiff_union_inter]

private lemma sdiff_card_le {n B k : ℕ} {A S : Finset ℕ} (hn0 : n ≠ 0) (hn_lt : n < 131072)
    (hB0 : 0 < B) (hSsub : S ⊆ n.primeFactors ∩ A)
    (hRB : ∀ p ∈ n.primeFactors \ A, B ≤ p)
    (hbig : 131072 ≤ (∏ p ∈ S, p) * B ^ (k + 1)) :
    (n.primeFactors \ A).card ≤ k := by
  have hprod_le_n : ∏ p ∈ n.primeFactors, p ≤ n := by
    calc ∏ p ∈ n.primeFactors, p
        ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          refine Finset.prod_le_prod' fun p hp => ?_
          have hpos : 1 ≤ n.factorization p :=
            Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn0
              (Nat.dvd_of_mem_primeFactors hp)
          exact Nat.le_self_pow (by omega) p
      _ = n := (Nat.prod_primeFactors_pow_factorization hn0).symm
  by_contra hgt
  have hge : k + 1 ≤ (n.primeFactors \ A).card := by omega
  have hprodR : B ^ (k + 1) ≤ ∏ p ∈ n.primeFactors \ A, p :=
    (Nat.pow_le_pow_right hB0 hge).trans (prod_primes_ge_lower hRB)
  have hprodS : ∏ p ∈ S, p ≤ ∏ p ∈ n.primeFactors ∩ A, p :=
    Finset.prod_le_prod_of_subset_of_one_le' hSsub (fun p hp _ =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_lt.le)
  have hfull : (∏ p ∈ n.primeFactors ∩ A, p) * (∏ p ∈ n.primeFactors \ A, p) =
      ∏ p ∈ n.primeFactors, p := (prod_eq_inter_mul_sdiff n.primeFactors A id).symm
  have hle' : (∏ p ∈ S, p) * B ^ (k + 1) ≤ ∏ p ∈ n.primeFactors, p := by
    rw [← hfull]; exact Nat.mul_le_mul hprodS hprodR
  omega

private lemma prime_ge_17_of_not_small {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) (h11 : p ≠ 11) (h13 : p ≠ 13) :
    17 ≤ p := by
  have h : ∀ q < 17, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by decide
  by_contra hlt
  rcases h p (by omega) hp with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

private lemma prime_ge_13_of_not_small {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) (h11 : p ≠ 11) :
    13 ≤ p := by
  have h : ∀ q < 13, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 := by decide
  by_contra hlt
  rcases h p (by omega) hp with rfl | rfl | rfl | rfl | rfl <;> contradiction

private lemma prime_ge_11_of_not_small {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) :
    11 ≤ p := by
  have h : ∀ q < 11, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by decide
  by_contra hlt
  rcases h p (by omega) hp with rfl | rfl | rfl | rfl <;> contradiction

private lemma prod_euler_case_not2 {n : ℕ} (hn0 : n ≠ 0) (hn_lt : n < 131072) (h2 : ¬ 2 ∣ n) :
    ∏ p ∈ n.primeFactors, eulerFac n p < (381 : ℝ) / 100 := by
  classical
  let A : Finset ℕ := {3, 5, 7, 11}
  let R : Finset ℕ := n.primeFactors \ A
  have hR_ge : ∀ p ∈ R, 13 ≤ p := by
    intro p hp
    have hpm := (Finset.mem_sdiff.mp hp).1
    have hpA := (Finset.mem_sdiff.mp hp).2
    refine prime_ge_13_of_not_small (Nat.prime_of_mem_primeFactors hpm)
      (fun h => h2 (h ▸ Nat.dvd_of_mem_primeFactors hpm))
      (fun h => hpA (by simp [A, h])) (fun h => hpA (by simp [A, h]))
      (fun h => hpA (by simp [A, h])) (fun h => hpA (by simp [A, h]))
  have hR_card : R.card ≤ 4 := sdiff_card_le hn0 hn_lt (by decide) (Finset.empty_subset _) hR_ge (by decide)
  rw [prod_eq_inter_mul_sdiff n.primeFactors A (eulerFac n)]
  have hA := prod_inter_std_le (n := n) (A := A) (S := {3, 5, 7, 11}) Finset.inter_subset_right (by decide)
  have hR_b := tail_euler_bound (n := n) (by decide) hR_ge hR_card
  have hnn2 : 0 ≤ ∏ p ∈ R, eulerFac n p :=
    Finset.prod_nonneg fun p hp => by linarith [eulerFac_ge_one (n := n) (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)]
  have hmul := mul_le_mul hA hR_b hnn2 (by simp; norm_num)
  have hval : (∏ p ∈ ({3, 5, 7, 11} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1))) *
      ((13 : ℝ) / ((13 : ℝ) - 1)) ^ 4 < 381 / 100 := by simp; norm_num
  linarith

private lemma prod_euler_case_2_not3 {n : ℕ} (hn0 : n ≠ 0) (hn_lt : n < 131072)
    (h2 : 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∏ p ∈ n.primeFactors, eulerFac n p < (381 : ℝ) / 100 := by
  classical
  let A : Finset ℕ := {2, 5, 7, 11}
  let R : Finset ℕ := n.primeFactors \ A
  have hR_ge : ∀ p ∈ R, 13 ≤ p := by
    intro p hp
    have hpm := (Finset.mem_sdiff.mp hp).1
    have hpA := (Finset.mem_sdiff.mp hp).2
    refine prime_ge_13_of_not_small (Nat.prime_of_mem_primeFactors hpm)
      (fun h => hpA (by simp [A, h]))
      (fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hpm))
      (fun h => hpA (by simp [A, h])) (fun h => hpA (by simp [A, h]))
      (fun h => hpA (by simp [A, h]))
  have h2m : 2 ∈ n.primeFactors ∩ A :=
    Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h2, hn0⟩, by simp [A]⟩
  have hnn2 : 0 ≤ ∏ p ∈ R, eulerFac n p :=
    Finset.prod_nonneg fun p hp => by linarith [eulerFac_ge_one (n := n) (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)]
  rw [prod_eq_inter_mul_sdiff n.primeFactors A (eulerFac n)]
  by_cases h57 : 5 ∣ n ∧ 7 ∣ n
  · have h5m : 5 ∈ n.primeFactors ∩ A :=
      Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h57.1, hn0⟩, by simp [A]⟩
    have h7m : 7 ∈ n.primeFactors ∩ A :=
      Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h57.2, hn0⟩, by simp [A]⟩
    have hR_card : R.card ≤ 2 := sdiff_card_le hn0 hn_lt (by decide) (S := {2, 5, 7}) (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) hR_ge (by decide)
    have hA := prod_inter_std_le (n := n) (A := A) (S := {2, 5, 7, 11}) Finset.inter_subset_right (by decide)
    have hR_b := tail_euler_bound (n := n) (by decide) hR_ge hR_card
    have hmul := mul_le_mul hA hR_b hnn2 (by simp; norm_num)
    have hval : (∏ p ∈ ({2, 5, 7, 11} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1))) *
        ((13 : ℝ) / ((13 : ℝ) - 1)) ^ 2 < 381 / 100 := by simp; norm_num
    linarith
  · have hR_card : R.card ≤ 4 := sdiff_card_le hn0 hn_lt (by decide) (S := {2}) (by
      intro x hx; rw [Finset.mem_singleton.mp hx]; exact h2m) hR_ge (by decide)
    have hR_b := tail_euler_bound (n := n) (by decide) hR_ge hR_card
    have hA_bound : ∏ p ∈ n.primeFactors ∩ A, eulerFac n p ≤ 2 * (5 / 4) * (11 / 10) := by
      rcases not_and_or.mp h57 with hn5 | hn7
      · have hsub : n.primeFactors ∩ A ⊆ {2, 7, 11} := by
          intro x hx
          have hxm := (Finset.mem_inter.mp hx).1
          have hxA := (Finset.mem_inter.mp hx).2
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA ⊢
          rcases hxA with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd (Nat.dvd_of_mem_primeFactors hxm) hn5
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        exact (prod_inter_std_le hsub (by decide)).trans (by simp; norm_num)
      · have hsub : n.primeFactors ∩ A ⊆ {2, 5, 11} := by
          intro x hx
          have hxm := (Finset.mem_inter.mp hx).1
          have hxA := (Finset.mem_inter.mp hx).2
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA ⊢
          rcases hxA with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd (Nat.dvd_of_mem_primeFactors hxm) hn7
          · exact Or.inr (Or.inr rfl)
        exact (prod_inter_std_le hsub (by decide)).trans (by simp; norm_num)
    have hmul := mul_le_mul hA_bound hR_b hnn2 (by norm_num)
    linarith [show (2 : ℝ) * (5 / 4) * (11 / 10) * ((13 : ℝ) / ((13 : ℝ) - 1)) ^ 4 < 381 / 100 by norm_num]

private lemma prod_euler_case_6_not57 {n : ℕ} (hn0 : n ≠ 0) (hn_lt : n < 131072)
    (h2 : 2 ∣ n) (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) :
    ∏ p ∈ n.primeFactors, eulerFac n p < (381 : ℝ) / 100 := by
  classical
  let A : Finset ℕ := {2, 3, 11, 13}
  let R : Finset ℕ := n.primeFactors \ A
  have hR_ge : ∀ p ∈ R, 17 ≤ p := by
    intro p hp
    have hpm := (Finset.mem_sdiff.mp hp).1
    have hpA := (Finset.mem_sdiff.mp hp).2
    refine prime_ge_17_of_not_small (Nat.prime_of_mem_primeFactors hpm)
      (fun h => hpA (by simp [A, h])) (fun h => hpA (by simp [A, h]))
      (fun h => h5 (h ▸ Nat.dvd_of_mem_primeFactors hpm))
      (fun h => h7 (h ▸ Nat.dvd_of_mem_primeFactors hpm))
      (fun h => hpA (by simp [A, h])) (fun h => hpA (by simp [A, h]))
  have h2m : 2 ∈ n.primeFactors ∩ A :=
    Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h2, hn0⟩, by simp [A]⟩
  have h3m : 3 ∈ n.primeFactors ∩ A :=
    Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h3, hn0⟩, by simp [A]⟩
  have hnn2 : 0 ≤ ∏ p ∈ R, eulerFac n p :=
    Finset.prod_nonneg fun p hp => by linarith [eulerFac_ge_one (n := n) (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)]
  rw [prod_eq_inter_mul_sdiff n.primeFactors A (eulerFac n)]
  by_cases h11 : 11 ∣ n
  · have h11m : 11 ∈ n.primeFactors ∩ A :=
      Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h11, hn0⟩, by simp [A]⟩
    by_cases h13 : 13 ∣ n
    · have h13m : 13 ∈ n.primeFactors ∩ A :=
        Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h13, hn0⟩, by simp [A]⟩
      have hR_card : R.card ≤ 1 := sdiff_card_le hn0 hn_lt (by decide) (S := {2, 3, 11, 13}) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption) hR_ge (by decide)
      have hA := prod_inter_std_le (n := n) (A := A) (S := {2, 3, 11, 13}) Finset.inter_subset_right (by decide)
      have hR_b := tail_euler_bound (n := n) (by decide) hR_ge hR_card
      have hmul := mul_le_mul hA hR_b hnn2 (by simp; norm_num)
      have hval : (∏ p ∈ ({2, 3, 11, 13} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1))) *
          ((17 : ℝ) / ((17 : ℝ) - 1)) ^ 1 < 381 / 100 := by simp; norm_num
      linarith
    · have hR_card : R.card ≤ 2 := sdiff_card_le hn0 hn_lt (by decide) (S := {2, 3, 11}) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption) hR_ge (by decide)
      have hsub : n.primeFactors ∩ A ⊆ {2, 3, 11} := by
        intro x hx
        have hxm := (Finset.mem_inter.mp hx).1
        have hxA := (Finset.mem_inter.mp hx).2
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA ⊢
        rcases hxA with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd (Nat.dvd_of_mem_primeFactors hxm) h13
      have hA := prod_inter_std_le hsub (by decide)
      have hR_b := tail_euler_bound (n := n) (by decide) hR_ge hR_card
      have hmul := mul_le_mul hA hR_b hnn2 (by simp; norm_num)
      have hval : (∏ p ∈ ({2, 3, 11} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1))) *
          ((17 : ℝ) / ((17 : ℝ) - 1)) ^ 2 < 381 / 100 := by simp; norm_num
      linarith
  · by_cases h13 : 13 ∣ n
    · have h13m : 13 ∈ n.primeFactors ∩ A :=
        Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h13, hn0⟩, by simp [A]⟩
      have hR_card : R.card ≤ 2 := sdiff_card_le hn0 hn_lt (by decide) (S := {2, 3, 13}) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption) hR_ge (by decide)
      have hsub : n.primeFactors ∩ A ⊆ {2, 3, 13} := by
        intro x hx
        have hxm := (Finset.mem_inter.mp hx).1
        have hxA := (Finset.mem_inter.mp hx).2
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA ⊢
        rcases hxA with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd (Nat.dvd_of_mem_primeFactors hxm) h11
        · exact Or.inr (Or.inr rfl)
      have hA := prod_inter_std_le hsub (by decide)
      have hR_b := tail_euler_bound (n := n) (by decide) hR_ge hR_card
      have hmul := mul_le_mul hA hR_b hnn2 (by simp; norm_num)
      have hval : (∏ p ∈ ({2, 3, 13} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1))) *
          ((17 : ℝ) / ((17 : ℝ) - 1)) ^ 2 < 381 / 100 := by simp; norm_num
      linarith
    · have hR_card : R.card ≤ 3 := sdiff_card_le hn0 hn_lt (by decide) (S := {2, 3}) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption) hR_ge (by decide)
      have hsub : n.primeFactors ∩ A ⊆ {2, 3} := by
        intro x hx
        have hxm := (Finset.mem_inter.mp hx).1
        have hxA := (Finset.mem_inter.mp hx).2
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA ⊢
        rcases hxA with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd (Nat.dvd_of_mem_primeFactors hxm) h11
        · exact absurd (Nat.dvd_of_mem_primeFactors hxm) h13
      have hA := prod_inter_std_le hsub (by decide)
      have hR_b := tail_euler_bound (n := n) (by decide) hR_ge hR_card
      have hmul := mul_le_mul hA hR_b hnn2 (by simp; norm_num)
      have hval : (∏ p ∈ ({2, 3} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1))) *
          ((17 : ℝ) / ((17 : ℝ) - 1)) ^ 3 < 381 / 100 := by simp; norm_num
      linarith

private lemma prod_euler_case_6_5or7 {n : ℕ} (hn0 : n ≠ 0) (hn_lt : n < 131072)
    (h2 : 2 ∣ n) (h3 : 3 ∣ n) (h5or7 : 5 ∣ n ∨ 7 ∣ n)
    (h60 : ¬ 60 ∣ n) (h84 : ¬ 84 ∣ n) (h210 : ¬ 210 ∣ n) :
    ∏ p ∈ n.primeFactors, eulerFac n p < (381 : ℝ) / 100 := by
  classical
  have hn4 : ¬ 4 ∣ n := by
    intro h4
    rcases h5or7 with h5 | h7
    · have h12 : 12 ∣ n := (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd h4 h3
      exact h60 ((by decide : Nat.Coprime 12 5).mul_dvd_of_dvd_of_dvd h12 h5)
    · have h12 : 12 ∣ n := (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd h4 h3
      exact h84 ((by decide : Nat.Coprime 12 7).mul_dvd_of_dvd_of_dvd h12 h7)
  have hn57 : ¬ (5 ∣ n ∧ 7 ∣ n) := by
    rintro ⟨h5, h7⟩
    have h6 : 6 ∣ n := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
    have h30 : 30 ∣ n := (by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6 h5
    exact h210 ((by decide : Nat.Coprime 30 7).mul_dvd_of_dvd_of_dvd h30 h7)
  let A : Finset ℕ := {2, 3, 5, 7}
  let R : Finset ℕ := n.primeFactors \ A
  have hR_ge : ∀ p ∈ R, 11 ≤ p := by
    intro p hp
    have hpm := (Finset.mem_sdiff.mp hp).1
    have hpA := (Finset.mem_sdiff.mp hp).2
    refine prime_ge_11_of_not_small (Nat.prime_of_mem_primeFactors hpm)
      (fun h => hpA (by simp [A, h])) (fun h => hpA (by simp [A, h]))
      (fun h => hpA (by simp [A, h])) (fun h => hpA (by simp [A, h]))
  have h2m : 2 ∈ n.primeFactors ∩ A :=
    Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h2, hn0⟩, by simp [A]⟩
  have h3m : 3 ∈ n.primeFactors ∩ A :=
    Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h3, hn0⟩, by simp [A]⟩
  have hR_card : R.card ≤ 3 := by
    rcases h5or7 with h5 | h7
    · have h5m : 5 ∈ n.primeFactors ∩ A :=
        Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h5, hn0⟩, by simp [A]⟩
      exact sdiff_card_le hn0 hn_lt (by decide) (S := {2, 3, 5}) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption) hR_ge (by decide)
    · have h7m : 7 ∈ n.primeFactors ∩ A :=
        Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h7, hn0⟩, by simp [A]⟩
      exact sdiff_card_le hn0 hn_lt (by decide) (S := {2, 3, 7}) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption) hR_ge (by decide)
  rw [prod_eq_inter_mul_sdiff n.primeFactors A (eulerFac n)]
  let g235 : ℕ → ℝ := fun p => if p = 2 then 3 / 2 else (p : ℝ) / ((p : ℝ) - 1)
  have hfg : ∀ p ∈ n.primeFactors ∩ A, eulerFac n p ≤ g235 p := by
    intro p _; dsimp only [eulerFac, g235]
    split_ifs with h1 h2' <;> simp_all
  have hA_bound : ∏ p ∈ n.primeFactors ∩ A, eulerFac n p ≤ (3 / 2) * (3 / 2) * (5 / 4) := by
    by_cases h5 : 5 ∣ n
    · have hn7 : ¬ 7 ∣ n := fun h7 => hn57 ⟨h5, h7⟩
      have hs : n.primeFactors ∩ A ⊆ {2, 3, 5} := by
        intro p hp
        have hpm := (Finset.mem_inter.mp hp).1
        have hpA := (Finset.mem_inter.mp hp).2
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hpA ⊢
        rcases hpA with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd (Nat.dvd_of_mem_primeFactors hpm) hn7
      calc ∏ p ∈ n.primeFactors ∩ A, eulerFac n p
          ≤ ∏ p ∈ n.primeFactors ∩ A, g235 p :=
            Finset.prod_le_prod (fun p hp => by
              linarith [eulerFac_ge_one (n := n) (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1)]) hfg
        _ ≤ ∏ p ∈ ({2, 3, 5} : Finset ℕ), g235 p :=
            real_prod_le_prod_of_subset hs (fun p hp => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl <;> norm_num [g235])
        _ = (3 / 2) * (3 / 2) * (5 / 4) := by simp [g235]; norm_num
    · have hs : n.primeFactors ∩ A ⊆ {2, 3, 7} := by
        intro p hp
        have hpm := (Finset.mem_inter.mp hp).1
        have hpA := (Finset.mem_inter.mp hp).2
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hpA ⊢
        rcases hpA with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd (Nat.dvd_of_mem_primeFactors hpm) h5
        · exact Or.inr (Or.inr rfl)
      calc ∏ p ∈ n.primeFactors ∩ A, eulerFac n p
          ≤ ∏ p ∈ n.primeFactors ∩ A, g235 p :=
            Finset.prod_le_prod (fun p hp => by
              linarith [eulerFac_ge_one (n := n) (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1)]) hfg
        _ ≤ ∏ p ∈ ({2, 3, 7} : Finset ℕ), g235 p :=
            real_prod_le_prod_of_subset hs (fun p hp => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl <;> norm_num [g235])
        _ ≤ (3 / 2) * (3 / 2) * (5 / 4) := by simp [g235]; norm_num
  have hR_b := tail_euler_bound (n := n) (by decide) hR_ge hR_card
  have hnn2 : 0 ≤ ∏ p ∈ R, eulerFac n p :=
    Finset.prod_nonneg fun p hp => by linarith [eulerFac_ge_one (n := n) (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)]
  have hmul := mul_le_mul hA_bound hR_b hnn2 (by norm_num)
  linarith [show ((3 : ℝ) / 2) * (3 / 2) * (5 / 4) * ((11 : ℝ) / ((11 : ℝ) - 1)) ^ 3 < 381 / 100 by norm_num]

/-- If `n < 131072` and `¬ (60 ∣ n)`, `¬ (84 ∣ n)`, `¬ (210 ∣ n)`, then `(σ 1 n : ℝ) < 381/100 * n`. -/
private lemma sigma_lt_of_not_special {n : ℕ} (hn0 : n ≠ 0) (hn_lt : n < 131072)
    (h60 : ¬ 60 ∣ n) (h84 : ¬ 84 ∣ n) (h210 : ¬ 210 ∣ n) :
    (σ 1 n : ℝ) < (381 : ℝ) / 100 * (n : ℝ) := by
  have hle := sigma_le_euler_prod hn0
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hP : ∏ p ∈ n.primeFactors, eulerFac n p < (381 : ℝ) / 100 := by
    by_cases h2 : 2 ∣ n
    · by_cases h3 : 3 ∣ n
      · by_cases h5 : 5 ∣ n
        · exact prod_euler_case_6_5or7 hn0 hn_lt h2 h3 (Or.inl h5) h60 h84 h210
        · by_cases h7 : 7 ∣ n
          · exact prod_euler_case_6_5or7 hn0 hn_lt h2 h3 (Or.inr h7) h60 h84 h210
          · exact prod_euler_case_6_not57 hn0 hn_lt h2 h3 h5 h7
      · exact prod_euler_case_2_not3 hn0 hn_lt h2 h3
    · exact prod_euler_case_not2 hn0 hn_lt h2
  exact lt_of_le_of_lt hle (by nlinarith)

end EulerProductPruning

section FastSigmaCertificate

/-- Pull out all powers of prime `p` from `n`, returning `(cofactor, σ 1 (p ^ e))`. -/
private def pullPrime (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (n, 1)
  | fuel + 1, n =>
    if n % p == 0 then
      let res := pullPrime p fuel (n / p)
      (res.1, res.2 * p + 1)
    else
      (n, 1)

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ (e + 1)) = σ 1 (p ^ e) * p + 1 := by
  have h0 : ∀ k, σ 1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
    intro k
    rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp
  rw [h0 (e + 1), h0 e]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, pow_succ, ← Finset.sum_mul]

private lemma pullPrime_spec {p : ℕ} (hp : p.Prime) :
    ∀ (fuel n : ℕ), 0 < n → n < 2 ^ fuel →
      let res := pullPrime p fuel n
      ∃ e : ℕ, 0 < res.1 ∧ ¬ p ∣ res.1 ∧ n = res.1 * p ^ e ∧ res.2 = σ 1 (p ^ e)
  | 0, n, hn0, hnlt => by simp at hnlt; omega
  | fuel + 1, n, hn0, hnlt => by
    unfold pullPrime
    split
    · rename_i hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      have hp2 : 2 ≤ p := hp.two_le
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn0 hdvd) hp.pos
      have hdiv_lt : n / p < 2 ^ fuel := by
        have h1 : n / p * 2 ≤ n := by
          calc n / p * 2 ≤ n / p * p := Nat.mul_le_mul_left _ hp2
            _ = n := Nat.div_mul_cancel hdvd
        have h2 : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := by ring
        omega
      obtain ⟨e, hr0, hndvd, hmul, hsig⟩ := pullPrime_spec hp fuel (n / p) hdiv_pos hdiv_lt
      refine ⟨e + 1, hr0, hndvd, ?_, ?_⟩
      · have h1 : n = n / p * p := (Nat.div_mul_cancel hdvd).symm
        calc n = n / p * p := h1
          _ = (pullPrime p fuel (n / p)).1 * p ^ e * p := congrArg (· * p) hmul
          _ = (pullPrime p fuel (n / p)).1 * p ^ (e + 1) := by rw [pow_succ, mul_assoc]
      · dsimp only
        rw [hsig, sigma_prime_pow_succ hp e]
    · rename_i hmod
      have hndvd : ¬ p ∣ n := fun h => hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
      exact ⟨0, hn0, hndvd, by simp, by simp⟩

private lemma pullPrime_sigma {p : ℕ} (hp : p.Prime) {fuel n : ℕ} (hn0 : 0 < n) (hnlt : n < 2 ^ fuel) :
    let res := pullPrime p fuel n
    0 < res.1 ∧ res.1 ∣ n ∧ ¬ p ∣ res.1 ∧ σ 1 n = σ 1 res.1 * res.2 := by
  obtain ⟨e, hr0, hndvd, hmul, hsig⟩ := pullPrime_spec hp fuel n hn0 hnlt
  refine ⟨hr0, ⟨p ^ e, hmul⟩, hndvd, ?_⟩
  have hcop : Nat.Coprime (pullPrime p fuel n).1 (p ^ e) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right e
  calc σ 1 n = σ 1 ((pullPrime p fuel n).1 * p ^ e) := congrArg (σ 1) hmul
    _ = σ 1 (pullPrime p fuel n).1 * σ 1 (p ^ e) :=
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
    _ = σ 1 (pullPrime p fuel n).1 * (pullPrime p fuel n).2 := by rw [hsig]

private def pullList : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], n, acc => (n, acc)
  | p :: ps, n, acc =>
    let res := pullPrime p 17 n
    pullList ps res.1 (acc * res.2)

private lemma pullList_spec : ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime) →
    ∀ (n acc : ℕ), 0 < n → n < 2 ^ 17 →
      let res := pullList ps n acc
      0 < res.1 ∧ res.1 ∣ n ∧ (∀ p ∈ ps, ¬ p ∣ res.1) ∧ acc * σ 1 n = res.2 * σ 1 res.1
  | [], _, n, acc, hn0, _ => ⟨hn0, dvd_refl n, fun _ h => by simp at h, by simp [pullList]⟩
  | p :: ps, hps, n, acc, hn0, hnlt => by
    have hp : p.Prime := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    obtain ⟨hr0, hrdvd, hpndvd, hsig⟩ := pullPrime_sigma hp hn0 hnlt
    have hrlt : (pullPrime p 17 n).1 < 2 ^ 17 :=
      lt_of_le_of_lt (Nat.le_of_dvd hn0 hrdvd) hnlt
    obtain ⟨hf0, hfdvd, hfps, hfsig⟩ :=
      pullList_spec ps hps' (pullPrime p 17 n).1 (acc * (pullPrime p 17 n).2) hr0 hrlt
    refine ⟨hf0, dvd_trans hfdvd hrdvd, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact fun h => hpndvd (dvd_trans h hfdvd)
      · exact hfps q hq'
    · dsimp only [pullList]
      rw [hsig, ← hfsig]
      ring

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private lemma prime_le_47_mem {q : ℕ} (hq : q.Prime) (hle : q ≤ 47) : q ∈ smallPrimes := by
  have h : ∀ k < 48, k.Prime → k ∈ smallPrimes := by decide
  exact h q (by omega) hq

private def fastSigma (n : ℕ) : ℕ :=
  let res := pullList smallPrimes n 1
  if res.1 == 1 then res.2 else res.2 * (res.1 + 1)

private lemma fastSigma_eq_sigma {m k : ℕ}
    (hm : m = 60 ∨ m = 84 ∨ m = 210) (hk0 : 0 < k) (hk_le : k ≤ 2184) (hmk_lt : m * k < 131072) :
    fastSigma (m * k) = σ 1 (m * k) := by
  have hm0 : 0 < m := by rcases hm with rfl | rfl | rfl <;> decide
  have hn0 : 0 < m * k := Nat.mul_pos hm0 hk0
  have hnlt : m * k < 2 ^ 17 := by simpa using hmk_lt
  have hps : ∀ p ∈ smallPrimes, p.Prime := by decide
  obtain ⟨hr0, hrdvd, hndvd, hsig⟩ := pullList_spec smallPrimes hps (m * k) 1 hn0 hnlt
  set res := pullList smallPrimes (m * k) 1
  have hcop : Nat.Coprime res.1 m := by
    have h2 : ¬ 2 ∣ res.1 := hndvd 2 (by decide)
    have h3 : ¬ 3 ∣ res.1 := hndvd 3 (by decide)
    have h5 : ¬ 5 ∣ res.1 := hndvd 5 (by decide)
    have h7 : ¬ 7 ∣ res.1 := hndvd 7 (by decide)
    have hc2 : Nat.Coprime res.1 2 := ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr h2).symm
    have hc3 : Nat.Coprime res.1 3 := ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3).symm
    have hc5 : Nat.Coprime res.1 5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).symm
    have hc7 : Nat.Coprime res.1 7 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm
    rcases hm with rfl | rfl | rfl
    · simpa [show (60 : ℕ) = 2 * 2 * 3 * 5 by decide] using
        ((hc2.mul_right hc2).mul_right hc3).mul_right hc5
    · simpa [show (84 : ℕ) = 2 * 2 * 3 * 7 by decide] using
        ((hc2.mul_right hc2).mul_right hc3).mul_right hc7
    · simpa [show (210 : ℕ) = 2 * 3 * 5 * 7 by decide] using
        ((hc2.mul_right hc3).mul_right hc5).mul_right hc7
  have hrdvd_k : res.1 ∣ k := hcop.dvd_of_dvd_mul_left hrdvd
  have hr_le : res.1 ≤ 2184 := le_trans (Nat.le_of_dvd hk0 hrdvd_k) hk_le
  unfold fastSigma
  change (if res.1 == 1 then res.2 else res.2 * (res.1 + 1)) = σ 1 (m * k)
  rw [one_mul] at hsig
  by_cases hr1 : res.1 = 1
  · simp [hr1, hsig]
  · simp only [beq_iff_eq, hr1, ↓reduceIte]
    have hr_prime : res.1.Prime := by
      by_contra hnp
      have hmf_prime : res.1.minFac.Prime := Nat.minFac_prime hr1
      have hmf_dvd : res.1.minFac ∣ res.1 := Nat.minFac_dvd res.1
      have hmf_sq : res.1.minFac ^ 2 ≤ res.1 := Nat.minFac_sq_le_self hr0 hnp
      have hmf_le : res.1.minFac ≤ 47 := by nlinarith
      exact hndvd res.1.minFac (prime_le_47_mem hmf_prime hmf_le) hmf_dvd
    have hsig_r : σ 1 res.1 = res.1 + 1 := by
      rw [ArithmeticFunction.sigma_one_apply, hr_prime.divisors, Finset.sum_pair (Ne.symm hr1), add_comm]
    rw [hsig, hsig_r]

private def thresh (n : ℕ) : ℕ :=
  if n < 10080 then 381
  else if n < 25200 then 394
  else if n < 55440 then 410
  else if n < 110880 then 425
  else 430

/-- Binary-tree checker for `2 ^ d` consecutive multiples `m * k, ..., m * (k + 2 ^ d - 1)`. -/
private def checkTree (m : ℕ) : ℕ → ℕ → Bool
  | k, 0 =>
    let n := m * k
    decide (fastSigma n * 100 < thresh n * n)
  | k, d + 1 =>
    checkTree m k d && checkTree m (k + 2 ^ d) d

private lemma checkTree_sound (m : ℕ) :
    ∀ (d k : ℕ), checkTree m k d = true →
      ∀ j, j < 2 ^ d → fastSigma (m * (k + j)) * 100 < thresh (m * (k + j)) * (m * (k + j))
  | 0, k, h, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [checkTree] using h
  | d + 1, k, h, j, hj => by
    unfold checkTree at h
    simp only [Bool.and_eq_true] at h
    by_cases hlt : j < 2 ^ d
    · exact checkTree_sound m d k h.1 j hlt
    · have ih := checkTree_sound m d (k + 2 ^ d) h.2 (j - 2 ^ d) (by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega)
      simpa [show k + 2 ^ d + (j - 2 ^ d) = k + j by omega] using ih

private lemma cert_60_1 : checkTree 60 85 8 = true := by decide +kernel
private lemma cert_60_2 : checkTree 60 341 8 = true := by decide +kernel
private lemma cert_60_3 : checkTree 60 597 8 = true := by decide +kernel
private lemma cert_60_4 : checkTree 60 853 8 = true := by decide +kernel
private lemma cert_60_5 : checkTree 60 1109 8 = true := by decide +kernel
private lemma cert_60_6 : checkTree 60 1365 8 = true := by decide +kernel
private lemma cert_60_7 : checkTree 60 1621 8 = true := by decide +kernel
private lemma cert_60_8 : checkTree 60 1877 8 = true := by decide +kernel
private lemma cert_60_9 : checkTree 60 1929 8 = true := by decide +kernel

private lemma cert_84_1 : checkTree 84 61 8 = true := by decide +kernel
private lemma cert_84_2 : checkTree 84 317 8 = true := by decide +kernel
private lemma cert_84_3 : checkTree 84 573 8 = true := by decide +kernel
private lemma cert_84_4 : checkTree 84 829 8 = true := by decide +kernel
private lemma cert_84_5 : checkTree 84 1085 8 = true := by decide +kernel
private lemma cert_84_6 : checkTree 84 1305 8 = true := by decide +kernel

private lemma cert_210_1 : checkTree 210 25 8 = true := by decide +kernel
private lemma cert_210_2 : checkTree 210 281 8 = true := by decide +kernel
private lemma cert_210_3 : checkTree 210 369 8 = true := by decide +kernel

private lemma special_bound_nat {n : ℕ} (hlo : 5040 < n) (hhi : n < 131072)
    (hspec : 60 ∣ n ∨ 84 ∣ n ∨ 210 ∣ n) :
    σ 1 n * 100 < thresh n * n := by
  rcases hspec with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk_lo : 85 ≤ k := by omega
    have hk_hi : k ≤ 2184 := by omega
    rw [← fastSigma_eq_sigma (Or.inl rfl) (by omega) hk_hi hhi]
    by_cases h1 : k < 341
    · simpa [show 85 + (k - 85) = k by omega] using checkTree_sound 60 8 85 cert_60_1 (k - 85) (by omega)
    · by_cases h2 : k < 597
      · simpa [show 341 + (k - 341) = k by omega] using checkTree_sound 60 8 341 cert_60_2 (k - 341) (by omega)
      · by_cases h3 : k < 853
        · simpa [show 597 + (k - 597) = k by omega] using checkTree_sound 60 8 597 cert_60_3 (k - 597) (by omega)
        · by_cases h4 : k < 1109
          · simpa [show 853 + (k - 853) = k by omega] using checkTree_sound 60 8 853 cert_60_4 (k - 853) (by omega)
          · by_cases h5 : k < 1365
            · simpa [show 1109 + (k - 1109) = k by omega] using checkTree_sound 60 8 1109 cert_60_5 (k - 1109) (by omega)
            · by_cases h6 : k < 1621
              · simpa [show 1365 + (k - 1365) = k by omega] using checkTree_sound 60 8 1365 cert_60_6 (k - 1365) (by omega)
              · by_cases h7 : k < 1877
                · simpa [show 1621 + (k - 1621) = k by omega] using checkTree_sound 60 8 1621 cert_60_7 (k - 1621) (by omega)
                · by_cases h8 : k < 1929
                  · simpa [show 1877 + (k - 1877) = k by omega] using checkTree_sound 60 8 1877 cert_60_8 (k - 1877) (by omega)
                  · simpa [show 1929 + (k - 1929) = k by omega] using checkTree_sound 60 8 1929 cert_60_9 (k - 1929) (by omega)
  · have hk_lo : 61 ≤ k := by omega
    have hk_hi : k ≤ 1560 := by omega
    rw [← fastSigma_eq_sigma (Or.inr (Or.inl rfl)) (by omega) (by omega) hhi]
    by_cases h1 : k < 317
    · simpa [show 61 + (k - 61) = k by omega] using checkTree_sound 84 8 61 cert_84_1 (k - 61) (by omega)
    · by_cases h2 : k < 573
      · simpa [show 317 + (k - 317) = k by omega] using checkTree_sound 84 8 317 cert_84_2 (k - 317) (by omega)
      · by_cases h3 : k < 829
        · simpa [show 573 + (k - 573) = k by omega] using checkTree_sound 84 8 573 cert_84_3 (k - 573) (by omega)
        · by_cases h4 : k < 1085
          · simpa [show 829 + (k - 829) = k by omega] using checkTree_sound 84 8 829 cert_84_4 (k - 829) (by omega)
          · by_cases h5 : k < 1305
            · simpa [show 1085 + (k - 1085) = k by omega] using checkTree_sound 84 8 1085 cert_84_5 (k - 1085) (by omega)
            · simpa [show 1305 + (k - 1305) = k by omega] using checkTree_sound 84 8 1305 cert_84_6 (k - 1305) (by omega)
  · have hk_lo : 25 ≤ k := by omega
    have hk_hi : k ≤ 624 := by omega
    rw [← fastSigma_eq_sigma (Or.inr (Or.inr rfl)) (by omega) (by omega) hhi]
    by_cases h1 : k < 281
    · simpa [show 25 + (k - 25) = k by omega] using checkTree_sound 210 8 25 cert_210_1 (k - 25) (by omega)
    · by_cases h2 : k < 369
      · simpa [show 281 + (k - 281) = k by omega] using checkTree_sound 210 8 281 cert_210_2 (k - 281) (by omega)
      · simpa [show 369 + (k - 369) = k by omega] using checkTree_sound 210 8 369 cert_210_3 (k - 369) (by omega)

private lemma thresh_div_lt_rhs {n : ℕ} (hlo : 5040 < n) :
    (thresh n : ℝ) / 100 < exp eulerMascheroniConstant * log (log (n : ℝ)) := by
  unfold thresh
  split_ifs with h1 h2 h3 h4
  · exact rhs_5041 (by omega)
  · exact rhs_10080 (by omega)
  · exact rhs_25200 (by omega)
  · exact rhs_55440 (by omega)
  · exact rhs_110880 (by omega)

end FastSigmaCertificate

private theorem robin_finite_interval :
    ∀ n : ℕ, 5040 < n → n < 131072 → 4 ≤ n.primeFactors.card →
      (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n) := by
  intro n hlo hhi _
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hspec : 60 ∣ n ∨ 84 ∣ n ∨ 210 ∣ n
  · have hnat : σ 1 n * 100 < thresh n * n := special_bound_nat hlo hhi hspec
    have hreal : (σ 1 n : ℝ) * 100 < (thresh n : ℝ) * (n : ℝ) := by exact_mod_cast hnat
    have hsig : (σ 1 n : ℝ) < ((thresh n : ℝ) / 100) * (n : ℝ) := by linarith
    have hrhs : (thresh n : ℝ) / 100 < exp eulerMascheroniConstant * log (log (n : ℝ)) :=
      thresh_div_lt_rhs hlo
    have hmul : ((thresh n : ℝ) / 100) * (n : ℝ) <
        (exp eulerMascheroniConstant * log (log (n : ℝ))) * (n : ℝ) :=
      mul_lt_mul_of_pos_right hrhs hnpos
    linarith
  · push Not at hspec
    obtain ⟨h60, h84, h210⟩ := hspec
    have hsig : (σ 1 n : ℝ) < (381 : ℝ) / 100 * (n : ℝ) :=
      sigma_lt_of_not_special (by omega) hhi h60 h84 h210
    have hrhs : (381 : ℝ) / 100 < exp eulerMascheroniConstant * log (log (n : ℝ)) :=
      rhs_5041 (by omega)
    have hmul : (381 : ℝ) / 100 * (n : ℝ) <
        (exp eulerMascheroniConstant * log (log (n : ℝ))) * (n : ℝ) :=
      mul_lt_mul_of_pos_right hrhs hnpos
    linarith

end OMA_Robin_FiniteInterval

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1.H2 :=
  OMA_Robin_FiniteInterval.robin_finite_interval
