import OMAStatements.S_mo_470495

open ArithmeticFunction
open scoped ENNReal

private noncomputable def w (s : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((n : ℝ)^s)⁻¹)

private theorem w_zero {s : ℝ} (hs : 0 < s) : w s 0 = 0 := by simp [w, Real.zero_rpow hs.ne']

private theorem w_mul (s : ℝ) (a b : ℕ) : w s (a * b) = w s a * w s b := by
  simp only [w, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_inv]
  rw [ENNReal.ofReal_mul (by positivity)]

private theorem w_pow (s : ℝ) (n k : ℕ) : w (s * k) n = w s (n^k) := by
  simp only [w, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg n), mul_comm s]

private theorem tsum_mul_fibers (F : ℕ × ℕ → ℝ≥0∞)
    (hzero : ∀ p, p.1 * p.2 = 0 → F p = 0) :
    ∑' p, F p = ∑' n : ℕ, ∑ p ∈ n.divisorsAntidiagonal, F p := by
  rw [← ENNReal.tsum_fiberwise F (fun p => p.1 * p.2)]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst n
    have he (p : (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {0}) : F p = 0 :=
      hzero p p.property
    simp [he]
  · have h :
        (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {n} =
          (↑n.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
        ext p
        simp [Nat.mem_divisorsAntidiagonal, hn]
    rw [h]
    exact Finset.tsum_subtype _ F

private theorem count_prime_power_divisors (n : ℕ) :
    (∑ d ∈ n.divisors, if IsPrimePow d then 1 else 0) = cardFactors n := by
  classical
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', pow_zero, if_neg not_isPrimePow_one,
      add_zero, cardFactors_apply_prime_pow hp]
    have hpow (i : ℕ) : IsPrimePow (p^(i+1)) := hp.prime.isPrimePow.pow (by omega)
    simp [hpow]
  | coprime a b ha hb hab ia ib =>
    simp only [← Finset.sum_filter] at ia ib ⊢
    rw [Nat.mul_divisors_filter_prime_pow hab, Finset.filter_union,
      Finset.sum_union (Nat.disjoint_divisors_filter_isPrimePow hab), ia, ib,
      cardFactors_mul (by omega) (by omega)]

private theorem zeta_weight {s : ℝ} (hs : 1 < s) :
    ENNReal.ofReal (riemannZeta (s : ℂ)).re = ∑' n, w s n := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs)]
  have h :
      (∑' n : ℕ, 1 / (n : ℂ) ^ (s : ℂ)) =
        ((∑' n : ℕ, 1 / (n : ℝ) ^ s : ℝ) : ℂ) := by
    simp only [one_div, Complex.ofReal_tsum, Complex.ofReal_inv,
      Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [h, Complex.ofReal_re]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ)^s) := by
    simpa only [one_div] using Real.summable_nat_rpow_inv.mpr hs
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
  simp only [w, one_div]

private theorem tsum_prime_powers (f : ℕ → ℝ≥0∞) :
    (∑' n : {n : ℕ // IsPrimePow n}, f n.val) =
      ∑' p : Nat.Primes, ∑' k : ℕ, f (p.val^(k+1)) := by
  rw [← ENNReal.tsum_prod]
  exact (Nat.Primes.prodNatEquiv.tsum_eq (fun n => f n.val)).symm

private theorem log_zeta_weight {s : ℝ} (hs : 1 < s) :
    ENNReal.ofReal (Real.log (riemannZeta (s : ℂ)).re) =
      ∑' p : Nat.Primes, ∑' k : ℕ, w s (p.val^k) * ENNReal.ofReal (1 / (k : ℝ)) := by
  rw [log_riemannZeta_eq hs]
  have hn (n : ℕ) : 0 ≤ Λ n / ((n : ℝ)^s * Real.log n) :=
    div_nonneg vonMangoldt_nonneg (mul_nonneg (by positivity)
      (by rcases n with _ | n <;> [simp; exact Real.log_nonneg (by exact_mod_cast n.succ_pos)]))
  have hle (n : ℕ) : Λ n / ((n : ℝ)^s * Real.log n) ≤ 1 / (n : ℝ)^s := by
    by_cases h : 1 < n
    · rw [mul_comm, ← div_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (div_le_one (Real.log_pos (by exact_mod_cast h))).mpr vonMangoldt_le_log
    · have hn' : n = 0 ∨ n = 1 := by omega
      rcases hn' with rfl | rfl <;> (simp [vonMangoldt_apply]; try positivity)
  have hsum := Summable.of_nonneg_of_le hn hle
    (by simpa only [one_div] using Real.summable_nat_rpow_inv.mpr hs)
  rw [ENNReal.ofReal_tsum_of_nonneg hn hsum]
  have hsupport :
      Function.support (fun n : ℕ => ENNReal.ofReal (Λ n / ((n : ℝ)^s * Real.log n))) ⊆
        {n | IsPrimePow n} := by
    intro n hn'
    by_contra h
    exact hn' (by simp [vonMangoldt_eq_zero_iff.mpr h])
  let f (n : ℕ) := ENNReal.ofReal (Λ n / ((n : ℝ)^s * Real.log n))
  calc
    (∑' n, f n) = ∑' n : {n : ℕ // IsPrimePow n}, f n.val :=
      (tsum_subtype_eq_of_support_subset hsupport).symm
    _ = ∑' p : Nat.Primes, ∑' k : ℕ, f (p.val^(k+1)) := tsum_prime_powers f
    _ = _ := ?_
  apply tsum_congr
  intro p
  rw [tsum_eq_zero_add' ENNReal.summable (f := fun k : ℕ =>
    w s (p.val^k) * ENNReal.ofReal (1 / (k : ℝ)))]
  simp only [Nat.cast_zero, div_zero, ENNReal.ofReal_zero, mul_zero, zero_add]
  apply tsum_congr
  intro k
  change ENNReal.ofReal (Λ (p.val^(k+1)) /
    (((p.val^(k+1) : ℕ) : ℝ)^s * Real.log ((p.val^(k+1) : ℕ) : ℝ))) = _
  rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime p.property]
  simp only [Nat.cast_pow, Real.log_pow]
  simp only [w, Nat.cast_pow]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hp := p.property.log_ne_zero
  have hp₀ : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hn' : ((p.val : ℝ) ^ (k + 1 : ℕ)) ^ s ≠ 0 := by positivity
  field_simp [hp]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_470495.main := by
  classical
  intro s hs
  have hs₀ : 0 < s := by linarith
  let powSum : ℝ≥0∞ := ∑' d : ℕ, if IsPrimePow d then w s d else 0
  have hconv :
      (∑' n : ℕ, ENNReal.ofReal ((cardFactors n : ℝ) / (n : ℝ)^s)) =
        (∑' n, w s n) * powSum := by
    rw [← ENNReal.tsum_mul_right]
    simp_rw [powSum, ← ENNReal.tsum_mul_left]
    rw [← ENNReal.tsum_prod, tsum_mul_fibers _
      (fun p hp => by rw [mul_eq_zero] at hp; rcases hp with h | h <;> simp [h, w_zero hs₀])]
    apply tsum_congr
    intro n
    calc
      _ = (cardFactors n : ℝ≥0∞) * w s n := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        rfl
      _ = ∑ p ∈ n.divisorsAntidiagonal,
          ((if IsPrimePow p.2 then 1 else 0) : ℝ≥0∞) * w s n := by
        rw [← Finset.sum_mul, Nat.sum_divisorsAntidiagonal' (fun _ d => if IsPrimePow d then 1 else 0)]
        exact congrArg (fun k : ℝ≥0∞ => k * w s n) (by
          rw [← count_prime_power_divisors n]
          push_cast
          exact Finset.sum_congr rfl (fun d _ => by split <;> simp_all))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, w_mul]
        split <;> simp_all [mul_comm]
  have hpows :
      powSum = ∑' p : Nat.Primes, ∑' k : ℕ, if k = 0 then 0 else w s (p.val ^ k) := by
    let f (n : ℕ) := if IsPrimePow n then w s n else 0
    have hsupport : Function.support f ⊆ {n : ℕ | IsPrimePow n} := by
      intro n hn
      by_contra h
      change ¬ IsPrimePow n at h
      exact hn (by simp [f, h])
    calc
      powSum = ∑' n : {n : ℕ // IsPrimePow n}, f n.val :=
        (tsum_subtype_eq_of_support_subset hsupport).symm
      _ = ∑' p : Nat.Primes, ∑' k : ℕ, f (p.val^(k+1)) := tsum_prime_powers f
      _ = _ := ?_
    apply tsum_congr
    intro p
    rw [tsum_eq_zero_add' ENNReal.summable (f := fun k : ℕ =>
      if k = 0 then 0 else w s (p.val ^ k))]
    simp only [if_true, zero_add, Nat.succ_ne_zero, if_false]
    exact tsum_congr (fun k => by
      rw [show f (p.val ^ (k + 1)) = w s (p.val ^ (k + 1)) by
        exact if_pos (p.property.prime.isPrimePow.pow (by omega))])
  have hlogweights :
      (∑' k : ℕ, ENNReal.ofReal
        ((Nat.totient (k + 1) : ℝ) / (k + 1) *
        Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re)) = powSum := by
    have hw (k : ℕ) :
        ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (k + 1) *
          Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re) =
        ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (k + 1)) *
          ENNReal.ofReal (Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re) :=
      ENNReal.ofReal_mul (by positivity)
    simp_rw [hw]
    rw [hpows]
    have term (k : ℕ) :
        ENNReal.ofReal (Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re) =
          ∑' p : Nat.Primes, ∑' l : ℕ, w s (p.val ^ (l * (k + 1))) *
            ENNReal.ofReal (1 / (l : ℝ)) := by
      have hk : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by simp
      rw [hk, log_zeta_weight (show 1 < s * (k + 1 : ℕ) by
        exact hs.trans_le (le_mul_of_one_le_right hs₀.le (by exact_mod_cast Nat.succ_pos k)))]
      apply tsum_congr
      intro p
      exact tsum_congr (fun l => by rw [w_pow, ← pow_mul])
    simp_rw [term, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro p
    let F (kl : ℕ × ℕ) : ℝ≥0∞ :=
      ENNReal.ofReal ((kl.1.totient : ℝ) / (kl.1 : ℝ)) *
         (w s (p.val ^ (kl.1 * kl.2)) * ENNReal.ofReal (1 / (kl.2 : ℝ)))
    have hz (kl : ℕ × ℕ) (h : kl.1 * kl.2 = 0) : F kl = 0 := by
      rcases mul_eq_zero.mp h with h | h <;> simp [F, h]
    have hspl : (∑' k : ℕ, ∑' l : ℕ, F (k+1,l)) = ∑' kl, F kl := by
      rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable
        (f := fun k : ℕ => ∑' l : ℕ, F (k,l))]
      simp [F]
    calc
      _ = ∑' k : ℕ, ∑' l : ℕ, F (k+1,l) := by
        apply tsum_congr
        intro k
        exact tsum_congr (fun l => by simp [F, mul_comm l, Nat.cast_add, Nat.cast_one])
      _ = ∑' kl, F kl := hspl
      _ = ∑' n : ℕ, ∑ kl ∈ n.divisorsAntidiagonal, F kl := tsum_mul_fibers F hz
      _ = _ := by
        apply tsum_congr
        intro n
        by_cases hn : n = 0
        · simp [hn]
        simp only [hn, if_false]
        calc
          _ = ∑ kl ∈ n.divisorsAntidiagonal, ENNReal.ofReal
              ((kl.1.totient : ℝ) / (n : ℝ)) * w s (p.val ^ n) := by
            apply Finset.sum_congr rfl
            intro kl hkl
            have hm := (Nat.mem_divisorsAntidiagonal.mp hkl).1
            have h₁ : (kl.1 : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.ne_zero_of_mem_divisorsAntidiagonal hkl).1
            have h₂ : (kl.2 : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.ne_zero_of_mem_divisorsAntidiagonal hkl).2
            simp only [F, hm]
            rw [mul_left_comm _ (w s (p.val ^ n)), ← ENNReal.ofReal_mul (by positivity),
              mul_comm _ (w s (p.val ^ n))]
            congr 2
            push_cast [← hm]
            field_simp
          _ = _ := by
            rw [← Finset.sum_mul, Nat.sum_divisorsAntidiagonal (fun d _ =>
              ENNReal.ofReal ((d.totient : ℝ) / (n : ℝ))),
              ← ENNReal.ofReal_sum_of_nonneg (by intro i hi; positivity), ← Finset.sum_div]
            norm_cast
            rw [Nat.sum_totient]
            simp [hn]
  constructor
  · rw [hconv, ← zeta_weight hs, hlogweights]
  · rw [hconv, ← zeta_weight hs]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (riemannZeta (s : ℂ)).re)) ?_)
    rw [zeta_weight hs]
    apply ENNReal.tsum_le_tsum
    intro n
    by_cases hn : IsPrimePow n <;> simp [hn]
