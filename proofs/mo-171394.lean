import OMAStatements.S_mo_171394

/-!
# Proof of mo-171394: Positive, Uni-modal, Log-concave Combinatorics

Source: https://mathoverflow.net/questions/171394
Credit: @zebramaster

We prove that for every positive, strictly unimodal, strictly log-concave real sequence `a`,
there exists `n : ℕ` such that the product of the `n`-th binomial transforms of `a(k+1) - a(k)`
and `a(k+1) + a(k)` is strictly negative.

Outline:
1. If the unimodal peak is `m = 0`, then `n = 0` already gives `(a 1 - a 0) * (a 1 + a 0) < 0`.
2. Otherwise `a` decays exponentially (`|a k| ≤ C * q ^ k` for some `0 < q < 1`), so its
   ordinary generating function `F(w) = ∑' k, a k * w ^ k` is holomorphic on `|w| < 1 / q`,
   and the Euler transform `B(z) = ∑' n, b n * z ^ n = (1 + z)⁻¹ * F(z / (1 + z))`
   (where `b n = Δ^n a 0`) converges on `|z| < 1 / (1 + q)` (radius `R > 1/2`) and continues
   holomorphically to `W = {z | 1 + z ≠ 0 ∧ ‖z / (1 + z)‖ < 1 / q}`.
3. The two sums equal `b (n + 1)` and `b (n + 1) + 2 * b n`, so assuming for contradiction
   that their product is `≥ 0` for all `n`, any positive non-decreasing weight sequence `α`
   satisfies `0 ≤ α (n + 1) ^ 2 * b (n + 1) ^ 2 + 2 * α (n + 1) * α n * b (n + 1) * b n`.
4. By weighted circle Parseval, for `H(z) = ∑' n, α n * b n * z ^ n` and `0 < r < R`:
   `(2π)⁻¹ ∫₀^{2π} ‖H(r e^{iθ})‖² (1 + 2 r cos θ) dθ ≥ α 0 ^ 2 * b 0 ^ 2`.
5. If `R = ∞`, taking `α = 1` and large `r` makes the positive arc `{1 + 2 r cos θ ≥ 0}`
   contribute at most `(∑ a k)^2 * (1 + 2 r) / r^2 → 0 < a 0 ^ 2`, contradiction.
6. If `1/2 < R < ∞`, we build an entire multiplier `φ(u) = ∑ c_k u^k` (`c_k ≥ 0`) whose
   non-decreasing weights `α n = ∑ c_k * (n + k).choose k` satisfy `∑ (α n * b n)^2 * R^(2n) = ∞`.
   On a single shifted disk `closedBall c (R + β c) ⊆ ball 0 R ∪ W`, Cauchy's derivative
   estimate bounds `H(z) = ∑ c_k * (1/k!) * (d^k/dz^k)(z^k B(z))` uniformly on the arc
   `{1 + 2 r cos θ ≥ -δ/4}`, while on the complementary arc `1 + 2 r cos θ < -δ/4` drives
   the Parseval integral to `-∞` as `r → R⁻`, contradiction.
-/

namespace MO171394Proof

open Complex MeasureTheory Filter Topology
open scoped Classical

section Elementary

/-- The `n`-th forward difference at `0`: `b a n = ∑_{k=0}^n C(n, k) (-1)^(n - k) a k`. -/
private def bSeq (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (-1 : ℝ) ^ (n - k) * a k

private lemma sum_diff_eq_bSeq_succ (a : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * (a (k + 1) - a k) * (-1 : ℝ) ^ (n - k)) = bSeq a (n + 1) := by
  unfold bSeq
  have h1 :
      (∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * (a (k + 1) - a k) * (-1 : ℝ) ^ (n - k)) =
      (∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * (-1 : ℝ) ^ (n - k) * a (k + 1)) -
      (∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * (-1 : ℝ) ^ (n - k) * a k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1]
  have hrhs :
      (∑ k ∈ Finset.range (n + 1 + 1), (Nat.choose (n + 1) k : ℝ) * (-1 : ℝ) ^ (n + 1 - k) * a k) =
      (∑ k ∈ Finset.range n,
        (Nat.choose (n + 1) (k + 1) : ℝ) * (-1 : ℝ) ^ (n + 1 - (k + 1)) * a (k + 1)) +
      a 0 * (-1 : ℝ) ^ (n + 1) + a (n + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero]
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero]
    push_cast; ring
  have hlhs1 :
      (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (-1 : ℝ) ^ (n - k) * a (k + 1)) =
      (∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) * (-1 : ℝ) ^ (n - k) * a (k + 1)) + a (n + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero]
    push_cast; ring
  have hlhs2 :
      (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (-1 : ℝ) ^ (n - k) * a k) =
      (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℝ) * (-1 : ℝ) ^ (n - (k + 1)) * a (k + 1)) +
      a 0 * (-1 : ℝ) ^ n := by
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero]
    push_cast; ring
  rw [hlhs1, hlhs2, hrhs]
  have hmid :
      (∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) * (-1 : ℝ) ^ (n - k) * a (k + 1)) -
      (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℝ) * (-1 : ℝ) ^ (n - (k + 1)) * a (k + 1)) =
      ∑ k ∈ Finset.range n,
        (Nat.choose (n + 1) (k + 1) : ℝ) * (-1 : ℝ) ^ (n + 1 - (k + 1)) * a (k + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hch : (Nat.choose (n + 1) (k + 1) : ℝ) =
        (Nat.choose n k : ℝ) + (Nat.choose n (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ n k
    have hsub : n + 1 - (k + 1) = n - k := by omega
    have hpow : (-1 : ℝ) ^ (n - k) = -((-1 : ℝ) ^ (n - (k + 1))) := by
      have : n - k = (n - (k + 1)) + 1 := by omega
      rw [this, pow_succ]
      ring
    rw [hch, hsub, hpow]
    ring
  have hpow0 : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by rw [pow_succ]; ring
  rw [hpow0]
  linarith [hmid]

private lemma sum_add_eq_bSeq_succ_add_two (a : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * (a (k + 1) + a k) * (-1 : ℝ) ^ (n - k)) =
      bSeq a (n + 1) + 2 * bSeq a n := by
  have hdiff := sum_diff_eq_bSeq_succ a n
  have hsub :
      (∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * (a (k + 1) + a k) * (-1 : ℝ) ^ (n - k)) -
      (∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * (a (k + 1) - a k) * (-1 : ℝ) ^ (n - k)) =
      2 * bSeq a n := by
    unfold bSeq
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  linarith

/-- Exponential decay for positive strictly unimodal strictly log-concave sequences
with peak `m ≥ 1`. -/
private lemma exp_decay_of_unimodal_logConcave (a : ℕ → ℝ)
    (hpos : ∀ k, 0 < a k) (m : ℕ) (_hm : 1 ≤ m)
    (hdec : ∀ k ≥ m, a (k + 1) < a k)
    (hlc : OMA.S_mo_171394.IsLogConcave a) :
    ∃ C > 0, ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ k : ℕ, |a k| ≤ C * q ^ k := by
  set q : ℝ := a (m + 1) / a m
  have hq0 : 0 < q := div_pos (hpos (m + 1)) (hpos m)
  have hq1 : q < 1 := (div_lt_one (hpos m)).mpr (hdec m le_rfl)
  -- Ratio monotonicity: a (k + 1) / a k ≤ q for all k ≥ m
  have hratio : ∀ k ≥ m, a (k + 1) / a k ≤ q := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hkm ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hstep := hlc (k + 1) hk1
      simp only [Nat.add_sub_cancel] at hstep
      -- hstep : a (k + 1) / a (k + 2) > a k / a (k + 1)
      have hinv : a (k + 2) / a (k + 1) < a (k + 1) / a k := by
        rw [div_lt_div_iff₀ (hpos (k + 1)) (hpos k)]
        rw [gt_iff_lt, div_lt_div_iff₀ (hpos (k + 1)) (hpos (k + 2))] at hstep
        nlinarith
      exact le_trans hinv.le ih
  have htail : ∀ k ≥ m, a k ≤ a m * q ^ (k - m) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hkm ih =>
      have hr : a (k + 1) ≤ q * a k := (div_le_iff₀ (hpos k)).mp (hratio k hkm)
      have hsub : k + 1 - m = (k - m) + 1 := by omega
      rw [hsub, pow_succ]
      nlinarith [hq0, ih]
  set C : ℝ := a m / q ^ m + ∑ i ∈ Finset.range m, a i / q ^ i + 1
  have hC0 : 0 < C := by
    have h1 : 0 < a m / q ^ m := div_pos (hpos m) (pow_pos hq0 m)
    have h2 : 0 ≤ ∑ i ∈ Finset.range m, a i / q ^ i :=
      Finset.sum_nonneg fun i _ => div_nonneg (hpos i).le (pow_pos hq0 i).le
    linarith
  refine ⟨C, hC0, q, hq0, hq1, fun k => ?_⟩
  rw [abs_of_pos (hpos k)]
  by_cases hkm : m ≤ k
  · have h1 := htail k hkm
    have hpow : q ^ (k - m) = q ^ k / q ^ m := by
      rw [eq_div_iff (pow_ne_zero m hq0.ne'), ← pow_add, Nat.sub_add_cancel hkm]
    rw [hpow] at h1
    have hCge : a m / q ^ m ≤ C := by
      have h2 : 0 ≤ ∑ i ∈ Finset.range m, a i / q ^ i :=
        Finset.sum_nonneg fun i _ => div_nonneg (hpos i).le (pow_pos hq0 i).le
      linarith
    calc a k ≤ a m * (q ^ k / q ^ m) := h1
      _ = (a m / q ^ m) * q ^ k := by ring
      _ ≤ C * q ^ k := mul_le_mul_of_nonneg_right hCge (pow_nonneg hq0.le k)
  · push Not at hkm
    have hmem : k ∈ Finset.range m := Finset.mem_range.mpr hkm
    have hle : a k / q ^ k ≤ ∑ i ∈ Finset.range m, a i / q ^ i :=
      Finset.single_le_sum (fun i _ => div_nonneg (hpos i).le (pow_pos hq0 i).le) hmem
    have hCge : a k / q ^ k ≤ C := by
      have h1 : 0 < a m / q ^ m := div_pos (hpos m) (pow_pos hq0 m)
      linarith
    have := mul_le_mul_of_nonneg_right hCge (pow_nonneg hq0.le k)
    rwa [div_mul_cancel₀ _ (pow_ne_zero k hq0.ne')] at this

private lemma abs_bSeq_le (a : ℕ → ℝ) {C q : ℝ} (_hC : 0 ≤ C) (_hq : 0 ≤ q)
    (ha : ∀ k, |a k| ≤ C * q ^ k) (n : ℕ) :
    |bSeq a n| ≤ C * (1 + q) ^ n := by
  unfold bSeq
  calc |∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (-1 : ℝ) ^ (n - k) * a k|
      ≤ ∑ k ∈ Finset.range (n + 1), |(Nat.choose n k : ℝ) * (-1 : ℝ) ^ (n - k) * a k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (C * q ^ k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
          abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (ha k) (Nat.cast_nonneg _)
    _ = C * ∑ k ∈ Finset.range (n + 1), q ^ k * 1 ^ (n - k) * (Nat.choose n k : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [one_pow, mul_one]
        ring
    _ = C * (q + 1) ^ n := by rw [← add_pow]
    _ = C * (1 + q) ^ n := by ring

/-- Lower bound `((n + k).choose k : ℝ) ≥ (n / k : ℝ) ^ k` for `k ≥ 1`. -/
private lemma choose_add_ge_div_pow (n : ℕ) :
    ∀ k : ℕ, 1 ≤ k → ((n : ℝ) / (k : ℝ)) ^ k ≤ ((n + k).choose k : ℝ) := by
  intro k hk
  have hdesc : (n : ℝ) ^ k ≤ ((n + k).descFactorial k : ℝ) := by
    have hnat : n ^ k ≤ (n + k).descFactorial k :=
      le_trans (Nat.pow_le_pow_left (by omega : n ≤ n + k + 1 - k) k)
        (Nat.pow_sub_le_descFactorial (n + k) k)
    exact_mod_cast hnat
  have hfact : ((k.factorial : ℕ) : ℝ) ≤ (k : ℝ) ^ k := by
    exact_mod_cast Nat.factorial_le_pow k
  have hkpos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (by omega)) k
  rw [div_pow, div_le_iff₀ hkpos]
  have hch : ((n + k).choose k : ℝ) * (k.factorial : ℝ) = ((n + k).descFactorial k : ℝ) := by
    rw [mul_comm]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n + k) k).symm
  calc (n : ℝ) ^ k ≤ ((n + k).descFactorial k : ℝ) := hdesc
    _ = ((n + k).choose k : ℝ) * (k.factorial : ℝ) := hch.symm
    _ ≤ ((n + k).choose k : ℝ) * (k : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hfact (Nat.cast_nonneg _)

end Elementary

section Parseval

private lemma integral_cos_mul_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ) =
      if k = 0 then 2 * Real.pi else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x => Real.sin ((k : ℝ) * x) / (k : ℝ))
          (Real.cos ((k : ℝ) * θ)) θ := by
      intro θ _
      have hd := ((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ
        ((hasDerivAt_id θ).const_mul (k : ℝ))).div_const (k : ℝ)
      have hval : Real.cos ((k : ℝ) * θ) * ((k : ℝ) * 1) / (k : ℝ) = Real.cos ((k : ℝ) * θ) := by
        field_simp [hkr]
      rwa [hval] at hd
    have hint : IntervalIntegrable (fun θ => Real.cos ((k : ℝ) * θ)) volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      have : (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [this]
      exact Real.sin_int_mul_pi (2 * k)
    simp [hsin]

private lemma integral_cos_sub_nat (n m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (((n : ℤ) - (m : ℤ) : ℝ) * θ) =
      if n = m then 2 * Real.pi else 0 := by
  have := integral_cos_mul_int ((n : ℤ) - (m : ℤ))
  have hcast : (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) = ((n : ℤ) - (m : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast] at this
  rw [this]
  by_cases h : n = m
  · simp [h]
  · have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
    simp [h, hne]

private lemma integral_cos_sub_mul_two_cos (n m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos (((n : ℤ) - (m : ℤ) : ℝ) * θ) * (2 * Real.cos θ) =
      if n = m + 1 ∨ m = n + 1 then 2 * Real.pi else 0 := by
  have htrig : ∀ θ : ℝ,
      Real.cos (((n : ℤ) - (m : ℤ) : ℝ) * θ) * (2 * Real.cos θ) =
        Real.cos ((((n : ℤ) - (m : ℤ) + 1 : ℤ) : ℝ) * θ) +
        Real.cos ((((n : ℤ) - (m : ℤ) - 1 : ℤ) : ℝ) * θ) := by
    intro θ
    have h1 := Real.cos_add (((n : ℤ) - (m : ℤ) : ℝ) * θ) θ
    have h2 := Real.cos_sub (((n : ℤ) - (m : ℤ) : ℝ) * θ) θ
    have ha : (((n : ℤ) - (m : ℤ) + 1 : ℤ) : ℝ) * θ = ((n : ℤ) - (m : ℤ) : ℝ) * θ + θ := by
      push_cast; ring
    have hb : (((n : ℤ) - (m : ℤ) - 1 : ℤ) : ℝ) * θ = ((n : ℤ) - (m : ℤ) : ℝ) * θ - θ := by
      push_cast; ring
    rw [ha, hb, h1, h2]
    ring
  simp_rw [htrig]
  have hint1 : IntervalIntegrable (fun θ : ℝ => Real.cos ((((n : ℤ) - (m : ℤ) + 1 : ℤ) : ℝ) * θ))
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (fun θ : ℝ => Real.cos ((((n : ℤ) - (m : ℤ) - 1 : ℤ) : ℝ) * θ))
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add hint1 hint2]
  rw [integral_cos_mul_int, integral_cos_mul_int]
  by_cases h1 : n = m + 1
  · simp [h1]
  · by_cases h2 : m = n + 1
    · simp [h2]
    · have ha : (n : ℤ) - (m : ℤ) + 1 ≠ 0 := by omega
      have hb : (n : ℤ) - (m : ℤ) - 1 ≠ 0 := by omega
      simp [h1, h2, ha, hb]

private lemma norm_sq_finite_trig_sum (d : ℕ → ℝ) (r : ℝ) (N : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Finset.range N, (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        d n * d m * r ^ (n + m) * Real.cos (((n : ℤ) - (m : ℤ) : ℝ) * θ) := by
  set S : ℂ := ∑ n ∈ Finset.range N, (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n
  have hnorm : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  have hconj : starRingEnd ℂ S =
      ∑ m ∈ Finset.range N, (d m : ℂ) * ((r : ℂ) * Complex.exp (-(θ * Complex.I))) ^ m := by
    simp only [S, map_sum, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 2
    simp [Complex.conj_I]
  rw [hconj, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  have hexp :
      ((d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n) *
      ((d m : ℂ) * ((r : ℂ) * Complex.exp (-(θ * Complex.I))) ^ m) =
      ((d n * d m * r ^ (n + m) : ℝ) : ℂ) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hmul :
        Complex.exp ((n : ℂ) * (θ * Complex.I)) * Complex.exp ((m : ℂ) * (-(θ * Complex.I))) =
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc ((d n : ℂ) * ((r : ℂ) ^ n * Complex.exp ((n : ℂ) * (θ * Complex.I)))) *
          ((d m : ℂ) * ((r : ℂ) ^ m * Complex.exp ((m : ℂ) * (-(θ * Complex.I)))))
        = ((d n : ℂ) * (d m : ℂ) * ((r : ℂ) ^ n * (r : ℂ) ^ m)) *
          (Complex.exp ((n : ℂ) * (θ * Complex.I)) *
            Complex.exp ((m : ℂ) * (-(θ * Complex.I)))) := by ring
      _ = ((d n * d m * r ^ (n + m) : ℝ) : ℂ) *
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
        rw [hmul, ← pow_add]
        push_cast
        rfl
  rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

private lemma parseval_finite_plain (d : ℕ → ℝ) (r : ℝ) (N : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑ n ∈ Finset.range N, (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 =
      ∑ n ∈ Finset.range N, d n ^ 2 * r ^ (2 * n) := by
  simp_rw [norm_sq_finite_trig_sum]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [intervalIntegral.integral_finsetSum fun m _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _]
    simp_rw [intervalIntegral.integral_const_mul, integral_cos_sub_nat]
    rw [Finset.mul_sum]
    have hsum : ∑ m ∈ Finset.range N,
        (2 * Real.pi)⁻¹ * (d n * d m * r ^ (n + m) * if n = m then 2 * Real.pi else 0) =
        (2 * Real.pi)⁻¹ * (d n * d n * r ^ (n + n) * (2 * Real.pi)) := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn
        have : n ≠ m := hmn.symm
        simp [this]
      · intro hni; exact absurd hn hni
    rw [hsum]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hpi]
    rw [sq, two_mul]
  · intro n _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma parseval_finite_weighted (d : ℕ → ℝ) (r : ℝ) (N : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑ n ∈ Finset.range (N + 1), (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 *
        (1 + 2 * r * Real.cos θ) =
      d 0 ^ 2 + ∑ n ∈ Finset.range N, (d (n + 1) ^ 2 + 2 * d (n + 1) * d n) * r ^ (2 * n + 2) := by
  have hsplit : ∀ θ : ℝ,
      ‖∑ n ∈ Finset.range (N + 1), (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 *
        (1 + 2 * r * Real.cos θ) =
      ‖∑ n ∈ Finset.range (N + 1), (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 +
      r * (‖∑ n ∈ Finset.range (N + 1), (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 *
        (2 * Real.cos θ)) := fun θ => by ring
  simp_rw [hsplit]
  have hcont1 : Continuous (fun θ : ℝ =>
      ‖∑ n ∈ Finset.range (N + 1), (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2) := by
    simp_rw [norm_sq_finite_trig_sum]
    fun_prop
  have hcont2 : Continuous (fun θ : ℝ =>
      r * (‖∑ n ∈ Finset.range (N + 1), (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 *
        (2 * Real.cos θ))) :=
    continuous_const.mul (hcont1.mul (continuous_const.mul Real.continuous_cos))
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
    mul_add, parseval_finite_plain d r (N + 1)]
  -- Compute the cosine-weighted integral
  have hcos :
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * (‖∑ n ∈ Finset.range (N + 1), (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 *
          (2 * Real.cos θ)) =
      ∑ n ∈ Finset.range N, (2 * d (n + 1) * d n) * r ^ (2 * n + 2) := by
    rw [intervalIntegral.integral_const_mul]
    simp_rw [norm_sq_finite_trig_sum, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum]
    · have hinner_int : ∀ n ∈ Finset.range (N + 1),
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ m ∈ Finset.range (N + 1),
            d n * d m * r ^ (n + m) * Real.cos (((n : ℤ) - (m : ℤ) : ℝ) * θ) * (2 * Real.cos θ)) =
          ∑ m ∈ Finset.range (N + 1), ∫ θ in (0 : ℝ)..(2 * Real.pi),
            d n * d m * r ^ (n + m) * Real.cos (((n : ℤ) - (m : ℤ) : ℝ) * θ) * (2 * Real.cos θ) :=
        fun n _ => intervalIntegral.integral_finsetSum fun m _ =>
          Continuous.intervalIntegrable (by fun_prop) _ _
      rw [Finset.sum_congr rfl hinner_int]
      have hterm : ∀ n m : ℕ,
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            d n * d m * r ^ (n + m) * Real.cos (((n : ℤ) - (m : ℤ) : ℝ) * θ) * (2 * Real.cos θ)) =
          d n * d m * r ^ (n + m) * (if n = m + 1 ∨ m = n + 1 then 2 * Real.pi else 0) := by
        intro n m
        have heq : (fun θ : ℝ => d n * d m * r ^ (n + m) *
              Real.cos (((n : ℤ) - (m : ℤ) : ℝ) * θ) * (2 * Real.cos θ)) =
            (fun θ : ℝ => (d n * d m * r ^ (n + m)) *
              (Real.cos (((n : ℤ) - (m : ℤ) : ℝ) * θ) * (2 * Real.cos θ))) := by
          ext θ; ring
        rw [heq, intervalIntegral.integral_const_mul, integral_cos_sub_mul_two_cos]
      simp_rw [hterm]
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      -- Simplify (2*pi)⁻¹ * (r * sum sum ...)
      have hinner :
          ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
            d n * d m * r ^ (n + m) * (if n = m + 1 ∨ m = n + 1 then 2 * Real.pi else 0) =
          (2 * Real.pi) * (2 * ∑ n ∈ Finset.range N, d (n + 1) * d n * r ^ (2 * n + 1)) := by
        -- Split the condition `n = m + 1 ∨ m = n + 1` into two disjoint sums
        have hdisj : ∀ n m : ℕ,
            (if n = m + 1 ∨ m = n + 1 then (2 * Real.pi : ℝ) else 0) =
            (if n = m + 1 then 2 * Real.pi else 0) + (if m = n + 1 then 2 * Real.pi else 0) := by
          intro n m
          by_cases h1 : n = m + 1
          · have h2 : m ≠ n + 1 := by omega
            rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero]
          · by_cases h2 : m = n + 1
            · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add]
            · rw [if_neg (by tauto), if_neg h1, if_neg h2, add_zero]
        simp_rw [hdisj, mul_add, Finset.sum_add_distrib]
        have hS1 :
            ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
              d n * d m * r ^ (n + m) * (if n = m + 1 then 2 * Real.pi else 0) =
            (2 * Real.pi) * ∑ k ∈ Finset.range N, d (k + 1) * d k * r ^ (2 * k + 1) := by
          rw [Finset.sum_range_succ']
          have hz : ∑ m ∈ Finset.range (N + 1),
              d 0 * d m * r ^ (0 + m) * (if (0 : ℕ) = m + 1 then 2 * Real.pi else 0) = 0 := by
            simp
          rw [hz, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkN : k < N := Finset.mem_range.mp hk
          rw [Finset.sum_eq_single k]
          · simp only [↓reduceIte]
            have : k + 1 + k = 2 * k + 1 := by omega
            rw [this]; ring
          · intro m _ hmk
            have : k + 1 ≠ m + 1 := by omega
            simp only [this, ↓reduceIte, mul_zero]
          · intro hki; exact absurd (Finset.mem_range.mpr (by omega)) hki
        have hS2 :
            ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
              d n * d m * r ^ (n + m) * (if m = n + 1 then 2 * Real.pi else 0) =
            (2 * Real.pi) * ∑ k ∈ Finset.range N, d (k + 1) * d k * r ^ (2 * k + 1) := by
          rw [Finset.sum_range_succ]
          have htop : ∑ m ∈ Finset.range (N + 1),
              d N * d m * r ^ (N + m) * (if m = N + 1 then 2 * Real.pi else 0) = 0 := by
            refine Finset.sum_eq_zero fun m hm => ?_
            have hmN : m < N + 1 := Finset.mem_range.mp hm
            have : m ≠ N + 1 := by omega
            simp [this]
          rw [htop, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkN : k < N := Finset.mem_range.mp hk
          rw [Finset.sum_eq_single (k + 1)]
          · simp only [↓reduceIte]
            have : k + (k + 1) = 2 * k + 1 := by omega
            rw [this]; ring
          · intro m _ hmk
            simp [hmk]
          · intro hki; exact absurd (Finset.mem_range.mpr (by omega)) hki
        rw [hS1, hS2]
        ring
      rw [hinner]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have : r ^ (2 * n + 2) = r * r ^ (2 * n + 1) := by rw [pow_succ']
      rw [this]
      field_simp [hpi]
    · intro n _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hcos, Finset.sum_range_succ']
  simp only [mul_zero, pow_zero, mul_one]
  rw [add_comm (∑ k ∈ Finset.range N, d (k + 1) ^ 2 * r ^ (2 * (k + 1))), add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have : 2 * (n + 1) = 2 * n + 2 := by omega
  rw [this]
  ring

/-- Plain Parseval identity for an absolutely convergent real power series on `|z| = r`. -/
private lemma parseval_plain (d : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hs : Summable (fun n => |d n| * r ^ n)) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑' n : ℕ, (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 =
      ∑' n : ℕ, d n ^ 2 * r ^ (2 * n) := by
  set M : ℝ := ∑' n : ℕ, |d n| * r ^ n
  have hMnn : 0 ≤ M := tsum_nonneg fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr n)
  have hterm_norm : ∀ θ : ℝ, ∀ n : ℕ,
      ‖(d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ = |d n| * r ^ n := by
    intro θ n
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hr]
  have hsumm_c : ∀ θ : ℝ, Summable (fun n => (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n) :=
    fun θ => Summable.of_norm (by simpa only [hterm_norm θ] using hs)
  have hbound : ∀ N : ℕ, ∀ θ : ℝ,
      ‖∑ n ∈ Finset.range N, (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 ≤ M ^ 2 := by
    intro N θ
    have h1 : ‖∑ n ∈ Finset.range N, (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ≤ M := by
      calc ‖∑ n ∈ Finset.range N, (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖
          ≤ ∑ n ∈ Finset.range N, ‖(d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ :=
            norm_sum_le _ _
        _ = ∑ n ∈ Finset.range N, |d n| * r ^ n := Finset.sum_congr rfl fun n _ => hterm_norm θ n
        _ ≤ M := hs.sum_le_tsum (Finset.range N) (fun n _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr n))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have htend_int :
      Tendsto (fun N : ℕ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ n ∈ Finset.range N, (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2)
        atTop (𝓝 ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖∑' n : ℕ, (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2)) := by
    refine Tendsto.const_mul _ ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M ^ 2) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun N => Continuous.aestronglyMeasurable ?_
      simp_rw [norm_sq_finite_trig_sum]
      fun_prop
    · refine Eventually.of_forall fun N => Eventually.of_forall fun θ _ => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound N θ
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ => ?_
      have ht := (hsumm_c θ).hasSum.tendsto_sum_nat
      exact (ht.norm).pow 2
  have hsq_summ : Summable (fun n => d n ^ 2 * r ^ (2 * n)) := by
    have hsq : Summable (fun n => (|d n| * r ^ n) ^ 2) := by
      have h1 : ∀ n, (|d n| * r ^ n) ^ 2 ≤ M * (|d n| * r ^ n) := fun n => by
        have hle : |d n| * r ^ n ≤ M :=
          hs.le_tsum n (fun k _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr k))
        rw [sq]
        exact mul_le_mul_of_nonneg_right hle (mul_nonneg (abs_nonneg _) (pow_nonneg hr n))
      exact (hs.mul_left M).of_nonneg_of_le (fun _ => sq_nonneg _) h1
    refine hsq.congr fun n => ?_
    rw [mul_pow, sq_abs, ← pow_mul, mul_comm n 2]
  have htend_rhs :
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, d n ^ 2 * r ^ (2 * n))
        atTop (𝓝 (∑' n : ℕ, d n ^ 2 * r ^ (2 * n))) :=
    hsq_summ.hasSum.tendsto_sum_nat
  simp_rw [parseval_finite_plain d r] at htend_int
  exact tendsto_nhds_unique htend_int htend_rhs

/-- Weighted Parseval identity for an absolutely convergent real power series on `|z| = r`. -/
private lemma parseval_weighted (d : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hs : Summable (fun n => |d n| * r ^ n)) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑' n : ℕ, (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 *
        (1 + 2 * r * Real.cos θ) =
      d 0 ^ 2 + ∑' n : ℕ, (d (n + 1) ^ 2 + 2 * d (n + 1) * d n) * r ^ (2 * n + 2) := by
  set M : ℝ := ∑' n : ℕ, |d n| * r ^ n
  have hMnn : 0 ≤ M := tsum_nonneg fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr n)
  have hterm_norm : ∀ θ : ℝ, ∀ n : ℕ,
      ‖(d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ = |d n| * r ^ n := by
    intro θ n
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hr]
  have hsumm_c : ∀ θ : ℝ, Summable (fun n => (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n) :=
    fun θ => Summable.of_norm (by simpa only [hterm_norm θ] using hs)
  have hbound : ∀ N : ℕ, ∀ θ : ℝ,
      ‖‖∑ n ∈ Finset.range (N + 1), (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 *
        (1 + 2 * r * Real.cos θ)‖ ≤ M ^ 2 * (1 + 2 * r) := by
    intro N θ
    have h1 : ‖∑ n ∈ Finset.range (N + 1), (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ≤ M := by
      calc ‖∑ n ∈ Finset.range (N + 1), (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖
          ≤ ∑ n ∈ Finset.range (N + 1), ‖(d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ :=
            norm_sum_le _ _
        _ = ∑ n ∈ Finset.range (N + 1), |d n| * r ^ n := Finset.sum_congr rfl fun n _ => hterm_norm θ n
        _ ≤ M := hs.sum_le_tsum (Finset.range (N + 1)) (fun n _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr n))
    have h2 : |1 + 2 * r * Real.cos θ| ≤ 1 + 2 * r := by
      calc |1 + 2 * r * Real.cos θ| ≤ |1| + |2 * r * Real.cos θ| := abs_add_le _ _
        _ = 1 + 2 * r * |Real.cos θ| := by
            rw [abs_one, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r)]
        _ ≤ 1 + 2 * r * 1 := by
            have := Real.abs_cos_le_one θ
            nlinarith
        _ = 1 + 2 * r := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2 (abs_nonneg _) (sq_nonneg M)
  have htend_int :
      Tendsto (fun N : ℕ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ n ∈ Finset.range (N + 1), (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 *
          (1 + 2 * r * Real.cos θ))
        atTop (𝓝 ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖∑' n : ℕ, (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 *
            (1 + 2 * r * Real.cos θ))) := by
    refine Tendsto.const_mul _ ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => M ^ 2 * (1 + 2 * r)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun N => Continuous.aestronglyMeasurable ?_
      refine Continuous.mul ?_ (continuous_const.add (continuous_const.mul Real.continuous_cos))
      simp_rw [norm_sq_finite_trig_sum]
      fun_prop
    · refine Eventually.of_forall fun N => Eventually.of_forall fun θ _ => hbound N θ
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ => ?_
      have ht := ((hsumm_c θ).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      exact ((ht.norm).pow 2).mul tendsto_const_nhds
  -- Summability of the RHS
  have hsq_summ : Summable (fun n => d n ^ 2 * r ^ (2 * n)) := by
    have hsq : Summable (fun n => (|d n| * r ^ n) ^ 2) := by
      have h1 : ∀ n, (|d n| * r ^ n) ^ 2 ≤ M * (|d n| * r ^ n) := fun n => by
        have hle : |d n| * r ^ n ≤ M :=
          hs.le_tsum n (fun k _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr k))
        rw [sq]
        exact mul_le_mul_of_nonneg_right hle (mul_nonneg (abs_nonneg _) (pow_nonneg hr n))
      exact (hs.mul_left M).of_nonneg_of_le (fun _ => sq_nonneg _) h1
    refine hsq.congr fun n => ?_
    rw [mul_pow, sq_abs, ← pow_mul, mul_comm n 2]
  have hrhs_summ : Summable (fun n => (d (n + 1) ^ 2 + 2 * d (n + 1) * d n) * r ^ (2 * n + 2)) := by
    have hshift : Summable (fun n => d (n + 1) ^ 2 * r ^ (2 * n + 2)) := by
      have := hsq_summ.comp_injective Nat.succ_injective
      refine this.congr fun n => ?_
      simp only [Function.comp_apply]
      have : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [this]
    have hcross : Summable (fun n => |2 * d (n + 1) * d n * r ^ (2 * n + 2)|) := by
      have hdom : Summable (fun n => d (n + 1) ^ 2 * r ^ (2 * n + 2) + r ^ 2 * (d n ^ 2 * r ^ (2 * n))) :=
        hshift.add (hsq_summ.mul_left (r ^ 2))
      refine hdom.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
      have hp : r ^ (2 * n + 2) = r ^ (n + 1) * (r * r ^ n) := by ring
      have hp1 : r ^ (2 * n + 2) = (r ^ (n + 1)) ^ 2 := by ring
      have hp2 : r ^ 2 * r ^ (2 * n) = (r * r ^ n) ^ 2 := by ring
      have hsq : 0 ≤ (|d (n + 1)| * r ^ (n + 1) - |d n| * (r * r ^ n)) ^ 2 := sq_nonneg _
      have habs : |2 * d (n + 1) * d n * r ^ (2 * n + 2)| =
          2 * (|d (n + 1)| * r ^ (n + 1)) * (|d n| * (r * r ^ n)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
          abs_of_nonneg (pow_nonneg hr _), hp]
        ring
      rw [habs]
      have hs1 : (|d (n + 1)| * r ^ (n + 1)) ^ 2 = d (n + 1) ^ 2 * r ^ (2 * n + 2) := by
        rw [mul_pow, sq_abs, hp1]
      have hs2 : (|d n| * (r * r ^ n)) ^ 2 = r ^ 2 * (d n ^ 2 * r ^ (2 * n)) := by
        rw [mul_pow, sq_abs, ← hp2]; ring
      nlinarith
    have hcomb := hshift.add hcross.of_abs
    refine hcomb.congr fun n => ?_
    ring
  have htend_rhs :
      Tendsto (fun N : ℕ =>
        d 0 ^ 2 + ∑ n ∈ Finset.range N, (d (n + 1) ^ 2 + 2 * d (n + 1) * d n) * r ^ (2 * n + 2))
        atTop (𝓝 (d 0 ^ 2 + ∑' n : ℕ, (d (n + 1) ^ 2 + 2 * d (n + 1) * d n) * r ^ (2 * n + 2))) :=
    tendsto_const_nhds.add hrhs_summ.hasSum.tendsto_sum_nat
  simp_rw [parseval_finite_weighted d r] at htend_int
  exact tendsto_nhds_unique htend_int htend_rhs

end Parseval

section PowerSeriesCalculus

/-- Term-by-term derivative of a complex power series on an open disk `Metric.ball 0 R`. -/
private lemma hasDerivAt_tsum_pow (c : ℕ → ℂ) {R : ℝ}
    (hs : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => ‖c n‖ * r ^ n))
    {z : ℂ} (hz : ‖z‖ < R) :
    HasDerivAt (fun w : ℂ => ∑' n : ℕ, c n * w ^ n)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * c (n + 1) * z ^ n) z := by
  let r₁ : ℝ := (‖z‖ + R) / 2
  let r₂ : ℝ := (r₁ + R) / 2
  have hz_lt_r1 : ‖z‖ < r₁ := by dsimp only [r₁]; linarith
  have hr1_lt_r2 : r₁ < r₂ := by dsimp only [r₁, r₂]; linarith
  have hr2_lt_R : r₂ < R := by dsimp only [r₁, r₂]; linarith
  have hr1_pos : 0 < r₁ := lt_of_le_of_lt (norm_nonneg z) hz_lt_r1
  have hr2_pos : 0 < r₂ := lt_trans hr1_pos hr1_lt_r2
  have hs2 : Summable (fun n => ‖c n‖ * r₂ ^ n) := hs r₂ hr2_pos.le hr2_lt_R
  -- Show ∑ (n+1) * ‖c (n+1)‖ * r₁^n < ∞
  have hratio : r₁ / r₂ < 1 := (div_lt_one hr2_pos).mpr hr1_lt_r2
  have hpoly : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (r₁ / r₂) ^ n ≤ K := by
    have ht : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (r₁ / r₂) ^ n) atTop (𝓝 0) := by
      have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
        (by rw [abs_of_nonneg (div_nonneg hr1_pos.le hr2_pos.le)]; exact hratio)
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr1_pos.le hr2_pos.le) hratio
      have h3 : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (r₁ / r₂) ^ n) =
          (fun n : ℕ => (n : ℝ) ^ 1 * (r₁ / r₂) ^ n + (r₁ / r₂) ^ n) := by
        ext n; push_cast; ring
      rw [h3, ← add_zero (0 : ℝ)]
      exact h1.add h2
    obtain ⟨M, hM⟩ := ht.bddAbove_range
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n => ?_⟩
    exact le_trans (hM ⟨n, rfl⟩) (le_max_left _ _)
  obtain ⟨K, hKpos, hK⟩ := hpoly
  have hs_deriv : Summable (fun n => ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ * r₁ ^ n) := by
    have hshift : Summable (fun n => (K / r₂) * (‖c (n + 1)‖ * r₂ ^ (n + 1))) :=
      (hs2.comp_injective Nat.succ_injective).mul_left (K / r₂)
    refine hshift.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    have hr1eq : r₁ ^ n = (r₁ / r₂) ^ n * r₂ ^ n := by
      symm
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr2_pos.ne')]
    rw [hr1eq, pow_succ]
    have hKn := hK n
    have hcn : 0 ≤ ‖c (n + 1)‖ := norm_nonneg _
    have hr2n : 0 ≤ r₂ ^ n := pow_nonneg hr2_pos.le n
    have hcancel : (K / r₂) * (‖c (n + 1)‖ * (r₂ ^ n * r₂)) = K * (‖c (n + 1)‖ * r₂ ^ n) := by
      field_simp [hr2_pos.ne']
    rw [hcancel]
    calc ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ * ((r₁ / r₂) ^ n * r₂ ^ n)
        = (((n + 1 : ℕ) : ℝ) * (r₁ / r₂) ^ n) * (‖c (n + 1)‖ * r₂ ^ n) := by ring
      _ ≤ K * (‖c (n + 1)‖ * r₂ ^ n) := mul_le_mul_of_nonneg_right hKn (mul_nonneg hcn hr2n)
  -- Apply hasDerivAt_of_tendstoUniformlyOn on Metric.ball 0 r₁
  have hunif : TendstoUniformlyOn
      (fun N : ℕ => fun w : ℂ => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) * c (n + 1) * w ^ n)
      (fun w : ℂ => ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * c (n + 1) * w ^ n)
      atTop (Metric.ball 0 r₁) := by
    refine tendstoUniformlyOn_tsum_nat hs_deriv fun n w hw => ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le n) (by positivity)
  have hfn : ∀ N : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r₁,
      HasDerivAt (fun x : ℂ => ∑ n ∈ Finset.range (N + 1), c n * x ^ n)
        (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) * c (n + 1) * w ^ n) w := by
    intro N w _
    have hd : HasDerivAt (fun x : ℂ => ∑ n ∈ Finset.range (N + 1), c n * x ^ n)
        (∑ n ∈ Finset.range (N + 1), c n * ((n : ℂ) * w ^ (n - 1))) w := by
      refine HasDerivAt.fun_sum fun n _ => ?_
      exact (hasDerivAt_pow n w).const_mul (c n)
    have heq : (∑ n ∈ Finset.range (N + 1), c n * ((n : ℂ) * w ^ (n - 1))) =
        ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) * c (n + 1) * w ^ n := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [Nat.add_sub_cancel]
      ring
    rwa [heq] at hd
  have hmem : z ∈ Metric.ball (0 : ℂ) r₁ := by rw [Metric.mem_ball, dist_zero_right]; exact hz_lt_r1
  exact hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hunif
    (Eventually.of_forall hfn) (fun w hw => by
      have hsw : Summable (fun n => c n * w ^ n) := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        refine Summable.of_norm ((hs r₁ hr1_pos.le (lt_trans hr1_lt_r2 hr2_lt_R)).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun n => ?_)
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le n) (norm_nonneg _)
      exact hsw.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) hmem

/-- `k`-th iterated derivative of `w ↦ ∑' n, c n * w ^ n` on `Metric.ball 0 R`. -/
private lemma iteratedDeriv_tsum_pow (k : ℕ) :
    ∀ (c : ℕ → ℂ) {R : ℝ}
      (_hs : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => ‖c n‖ * r ^ n))
      {z : ℂ} (_hz : ‖z‖ < R),
      iteratedDeriv k (fun w : ℂ => ∑' n : ℕ, c n * w ^ n) z =
        ∑' n : ℕ, ((Nat.descFactorial (n + k) k : ℕ) : ℂ) * c (n + k) * z ^ n := by
  induction k with
  | zero =>
    intro c R _ z _
    simp
  | succ k ih =>
    intro c R hs z hz
    rw [iteratedDeriv_succ]
    have hball : ∀ w ∈ Metric.ball (0 : ℂ) R,
        iteratedDeriv k (fun x : ℂ => ∑' n : ℕ, c n * x ^ n) w =
          ∑' n : ℕ, ((Nat.descFactorial (n + k) k : ℕ) : ℂ) * c (n + k) * w ^ n := by
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact ih c hs hw
    have hmem : z ∈ Metric.ball (0 : ℂ) R := by rw [Metric.mem_ball, dist_zero_right]; exact hz
    have hdeq : deriv (iteratedDeriv k (fun x : ℂ => ∑' n : ℕ, c n * x ^ n)) z =
        deriv (fun w : ℂ => ∑' n : ℕ,
          (((Nat.descFactorial (n + k) k : ℕ) : ℂ) * c (n + k)) * w ^ n) z := by
      refine Filter.EventuallyEq.deriv_eq ?_
      exact Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball 0 R, Metric.isOpen_ball.mem_nhds hmem, hball⟩
    rw [hdeq]
    -- Check summability of the k-th derivative series on every r < R
    have hs_k : ∀ r : ℝ, 0 ≤ r → r < R →
        Summable (fun n => ‖((Nat.descFactorial (n + k) k : ℕ) : ℂ) * c (n + k)‖ * r ^ n) := by
      intro r hr hrR
      let r₂ : ℝ := (r + R) / 2
      have hr_lt : r < r₂ := by dsimp only [r₂]; linarith
      have hr2_lt : r₂ < R := by dsimp only [r₂]; linarith
      have hr2_pos : 0 < r₂ := lt_of_le_of_lt hr hr_lt
      have hs2 := hs r₂ hr2_pos.le hr2_lt
      have hrat : r / r₂ < 1 := (div_lt_one hr2_pos).mpr hr_lt
      have hpoly : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ((n + k : ℕ) : ℝ) ^ k * (r / r₂) ^ n ≤ K := by
        have ht : Tendsto (fun n : ℕ => ((n + k : ℕ) : ℝ) ^ k * (r / r₂) ^ n) atTop (𝓝 0) := by
          have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one k
            (by rw [abs_of_nonneg (div_nonneg hr hr2_pos.le)]; exact hrat)
          have h2 : Tendsto (fun n : ℕ => ((n + k : ℕ) : ℝ) ^ k * (r / r₂) ^ (n + k)) atTop (𝓝 0) :=
            h1.comp (tendsto_add_atTop_nat k)
          by_cases hr0 : r = 0
          · subst hr0
            have : ∀ᶠ n in atTop, ((n + k : ℕ) : ℝ) ^ k * ((0 : ℝ) / r₂) ^ n = 0 := by
              filter_upwards [eventually_ge_atTop 1] with n hn
              simp [zero_div, zero_pow (by omega : n ≠ 0)]
            exact tendsto_const_nhds.congr' (this.mono fun _ h => h.symm)
          · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
            have hne : (r / r₂) ^ k ≠ 0 := pow_ne_zero k (div_pos hrpos hr2_pos).ne'
            have hmul : Tendsto (fun n : ℕ => (((n + k : ℕ) : ℝ) ^ k * (r / r₂) ^ (n + k)) *
                ((r / r₂) ^ k)⁻¹) atTop (𝓝 (0 * ((r / r₂) ^ k)⁻¹)) :=
              h2.mul tendsto_const_nhds
            rw [zero_mul] at hmul
            refine hmul.congr fun n => ?_
            rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hne, mul_one]
        obtain ⟨M, hM⟩ := ht.bddAbove_range
        refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n => ?_⟩
        exact le_trans (hM ⟨n, rfl⟩) (le_max_left _ _)
      obtain ⟨K, hKpos, hK⟩ := hpoly
      have hshift : Summable (fun n => (K / r₂ ^ k) * (‖c (n + k)‖ * r₂ ^ (n + k))) :=
        (hs2.comp_injective (add_left_injective k)).mul_left (K / r₂ ^ k)
      refine hshift.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      rw [norm_mul, Complex.norm_natCast]
      have hdf : ((Nat.descFactorial (n + k) k : ℕ) : ℝ) ≤ ((n + k : ℕ) : ℝ) ^ k := by
        exact_mod_cast Nat.descFactorial_le_pow (n + k) k
      have hrpow : r ^ n = (r / r₂) ^ n * r₂ ^ n := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr2_pos.ne')]
      have hcancel : (K / r₂ ^ k) * (‖c (n + k)‖ * r₂ ^ (n + k)) = K * (‖c (n + k)‖ * r₂ ^ n) := by
        rw [pow_add]
        field_simp [pow_ne_zero k hr2_pos.ne']
      rw [hrpow, hcancel]
      calc ((Nat.descFactorial (n + k) k : ℕ) : ℝ) * ‖c (n + k)‖ * ((r / r₂) ^ n * r₂ ^ n)
          ≤ ((n + k : ℕ) : ℝ) ^ k * ‖c (n + k)‖ * ((r / r₂) ^ n * r₂ ^ n) := by
            gcongr
        _ = (((n + k : ℕ) : ℝ) ^ k * (r / r₂) ^ n) * (‖c (n + k)‖ * r₂ ^ n) := by ring
        _ ≤ K * (‖c (n + k)‖ * r₂ ^ n) :=
            mul_le_mul_of_nonneg_right (hK n) (mul_nonneg (norm_nonneg _) (pow_nonneg hr2_pos.le n))
    have hderiv := hasDerivAt_tsum_pow (fun n => ((Nat.descFactorial (n + k) k : ℕ) : ℂ) * c (n + k))
      hs_k hz
    rw [hderiv.deriv]
    refine tsum_congr fun n => ?_
    have hidx : n + 1 + k = n + (k + 1) := by omega
    have hdf : (n + 1) * Nat.descFactorial (n + 1 + k) k = Nat.descFactorial (n + (k + 1)) (k + 1) := by
      rw [hidx, Nat.descFactorial_succ]
      have : n + (k + 1) - k = n + 1 := by omega
      rw [this, mul_comm]
    have hdfc : ((n + 1 : ℕ) : ℂ) * ((Nat.descFactorial (n + 1 + k) k : ℕ) : ℂ) =
        ((Nat.descFactorial (n + (k + 1)) (k + 1) : ℕ) : ℂ) := by
      exact_mod_cast hdf
    rw [hidx] at hdfc ⊢
    rw [← mul_assoc ((n + 1 : ℕ) : ℂ), hdfc]

/-- Specifically: `(k ! : ℂ)⁻¹ * iteratedDeriv k (fun w => w ^ k * ∑' n, b n * w ^ n) z`
equals `∑' n, ((n + k).choose k : ℂ) * b n * z ^ n` on `Metric.ball 0 R`. -/
private lemma inv_factorial_mul_iteratedDeriv_pow_mul (b : ℕ → ℝ) (k : ℕ) {R : ℝ}
    (hs : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => |b n| * r ^ n))
    {z : ℂ} (hz : ‖z‖ < R) :
    ((k.factorial : ℕ) : ℂ)⁻¹ *
      iteratedDeriv k (fun w : ℂ => w ^ k * ∑' n : ℕ, (b n : ℂ) * w ^ n) z =
      ∑' n : ℕ, ((Nat.choose (n + k) k : ℕ) : ℂ) * (b n : ℂ) * z ^ n := by
  let c : ℕ → ℂ := fun m => if k ≤ m then (b (m - k) : ℂ) else 0
  have hfun : (fun w : ℂ => w ^ k * ∑' n : ℕ, (b n : ℂ) * w ^ n) =
      (fun w : ℂ => ∑' m : ℕ, c m * w ^ m) := by
    ext w
    rw [← tsum_mul_left]
    have heq : (fun m : ℕ => c (m + k) * w ^ (m + k)) =
        (fun m : ℕ => w ^ k * ((b m : ℂ) * w ^ m)) := by
      ext m
      simp only [c, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
      ring
    rw [← heq]
    symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun ⟨m, _⟩ => m + k) ?_ ?_ ?_
    · intro ⟨m₁, _⟩ ⟨m₂, _⟩ h
      exact Subtype.ext (Nat.add_right_cancel h)
    · intro m hm
      have hkm : k ≤ m := by
        by_contra hlt
        simp only [Function.mem_support, ne_eq, c, hlt, ↓reduceIte, zero_mul, not_true_eq_false] at hm
      refine ⟨⟨m - k, ?_⟩, Nat.sub_add_cancel hkm⟩
      simp only [Function.mem_support, ne_eq, c, Nat.le_add_left, ↓reduceIte,
        Nat.add_sub_cancel, Nat.sub_add_cancel hkm] at hm ⊢
      simpa [c, hkm] using hm
    · intro ⟨m, _⟩; rfl
  rw [hfun]
  have hsc : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun m => ‖c m‖ * r ^ m) := by
    intro r hr hrR
    have hshift : Summable (fun n => r ^ k * (|b n| * r ^ n)) := (hs r hr hrR).mul_left (r ^ k)
    rw [← summable_nat_add_iff k]
    refine hshift.congr fun n => ?_
    simp only [c, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Complex.norm_real,
      Real.norm_eq_abs, pow_add]
    ring
  rw [iteratedDeriv_tsum_pow k c hsc hz, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [c, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
  have hch : ((Nat.choose (n + k) k : ℕ) : ℂ) * ((k.factorial : ℕ) : ℂ) =
      ((Nat.descFactorial (n + k) k : ℕ) : ℂ) := by
    rw [mul_comm]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n + k) k).symm
  have hfac0 : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← hch]
  field_simp [hfac0]

end PowerSeriesCalculus

section EulerTransform

/-- Negative binomial power series: `(1 + z)⁻¹ * (z / (1 + z)) ^ k = ∑' n, (-1)^(n-k) C(n,k) z^n`
for `‖z‖ < 1`. -/
private lemma hasSum_inv_one_add_pow (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => ((Nat.choose (m + k) k : ℕ) : ℂ) * (-1 : ℂ) ^ m * z ^ (m + k))
      ((1 + z)⁻¹ * (z / (1 + z)) ^ k) := by
  have h1z : 1 + z ≠ 0 := by
    intro h
    have : z = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, norm_neg, norm_one] at hz
    exact lt_irrefl 1 hz
  have hgeom : ∀ j : ℕ,
      HasSum (fun m : ℕ => ((Nat.choose (m + j) j : ℕ) : ℂ) * (-z) ^ m) ((1 + z)⁻¹ ^ (j + 1)) := by
    intro j
    induction j with
    | zero =>
      simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one]
      have h := hasSum_geometric_of_norm_lt_one (by rwa [norm_neg] : ‖-z‖ < 1)
      simpa [sub_neg_eq_add] using h
    | succ j ih =>
      have h0 := hasSum_geometric_of_norm_lt_one (by rwa [norm_neg] : ‖-z‖ < 1)
      have h0' : HasSum (fun m : ℕ => (-z) ^ m) (1 + z)⁻¹ := by simpa [sub_neg_eq_add] using h0
      have hs0 : Summable (fun m : ℕ => ‖(-z) ^ m‖) := by
        simpa [norm_pow, norm_neg] using summable_geometric_of_lt_one (norm_nonneg z) hz
      have hsj : Summable (fun m : ℕ => ‖((Nat.choose (m + j) j : ℕ) : ℂ) * (-z) ^ m‖) := by
        -- Compare with Cauchy product bound or direct ratio test
        let r : ℝ := (‖z‖ + 1) / 2
        have hzr : ‖z‖ < r := by dsimp only [r]; linarith
        have hr1 : r < 1 := by dsimp only [r]; linarith
        have hrpos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
        have hrat : ‖z‖ / r < 1 := (div_lt_one hrpos).mpr hzr
        have hpoly : ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, ((m + j : ℕ) : ℝ) ^ j * (‖z‖ / r) ^ m ≤ K := by
          have ht : Tendsto (fun m : ℕ => ((m + j : ℕ) : ℝ) ^ j * (‖z‖ / r) ^ m) atTop (𝓝 0) := by
            by_cases hz0 : ‖z‖ = 0
            · have : ∀ᶠ m in atTop, ((m + j : ℕ) : ℝ) ^ j * (‖z‖ / r) ^ m = 0 := by
                filter_upwards [eventually_ge_atTop 1] with m hm
                simp [hz0, zero_div, zero_pow (by omega : m ≠ 0)]
              exact tendsto_const_nhds.congr' (this.mono fun _ h => h.symm)
            · have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
              have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one j
                (by rw [abs_of_nonneg (div_nonneg (norm_nonneg z) hrpos.le)]; exact hrat)
              have h2 := h1.comp (tendsto_add_atTop_nat j)
              have hne : (‖z‖ / r) ^ j ≠ 0 := pow_ne_zero j (div_pos hzpos hrpos).ne'
              have h3 := h2.mul (tendsto_const_nhds (x := ((‖z‖ / r) ^ j)⁻¹))
              rw [zero_mul] at h3
              refine h3.congr fun m => ?_
              simp only [Function.comp_apply]
              rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hne, mul_one]
          obtain ⟨M, hM⟩ := ht.bddAbove_range
          exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
            fun m => le_trans (hM ⟨m, rfl⟩) (le_max_left _ _)⟩
        obtain ⟨K, _, hK⟩ := hpoly
        refine ((summable_geometric_of_lt_one hrpos.le hr1).mul_left K).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun m => ?_
        rw [norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
        have hch : ((Nat.choose (m + j) j : ℕ) : ℝ) ≤ ((m + j : ℕ) : ℝ) ^ j := by
          calc ((Nat.choose (m + j) j : ℕ) : ℝ)
              ≤ ((Nat.descFactorial (m + j) j : ℕ) : ℝ) := by
                exact_mod_cast (by
                  rw [Nat.descFactorial_eq_factorial_mul_choose]
                  exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos j))
            _ ≤ ((m + j : ℕ) : ℝ) ^ j := by exact_mod_cast Nat.descFactorial_le_pow (m + j) j
        have hzp : ‖z‖ ^ m = (‖z‖ / r) ^ m * r ^ m := by
          symm
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero m hrpos.ne')]
        rw [hzp]
        calc ((Nat.choose (m + j) j : ℕ) : ℝ) * ((‖z‖ / r) ^ m * r ^ m)
            ≤ ((m + j : ℕ) : ℝ) ^ j * ((‖z‖ / r) ^ m * r ^ m) := by gcongr
          _ = (((m + j : ℕ) : ℝ) ^ j * (‖z‖ / r) ^ m) * r ^ m := by ring
          _ ≤ K * r ^ m := mul_le_mul_of_nonneg_right (hK m) (pow_nonneg hrpos.le m)
      have hprod_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsj hs0
      have hprod_summ := (summable_norm_sum_mul_antidiagonal_of_summable_norm hsj hs0).of_norm
      have hprod := hprod_summ.hasSum
      rw [← hprod_eq, ih.tsum_eq, h0'.tsum_eq, ← pow_succ] at hprod
      refine hprod.congr_fun fun n => ?_
      symm
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun p q => ((Nat.choose (p + j) j : ℕ) : ℂ) * (-z) ^ p * (-z) ^ q)]
      have hhsnat : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), Nat.choose (i + j) j =
          Nat.choose (m + (j + 1)) (j + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          have h1 : m + 1 + (j + 1) = (m + j + 1) + 1 := by omega
          have h2 : m + (j + 1) = m + j + 1 := by omega
          have h3 : m + 1 + j = m + j + 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ (m + j + 1) j, add_comm]
      have hhs : (∑ i ∈ Finset.range (n + 1),
          ((Nat.choose (i + j) j : ℕ) : ℂ) * (-z) ^ i * (-z) ^ (n - i)) =
          ((∑ i ∈ Finset.range (n + 1), Nat.choose (i + j) j : ℕ) : ℂ) * (-z) ^ n := by
        rw [Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hin]
      rw [hhs, hhsnat n]
  have hmul := (hgeom k).mul_left (z ^ k)
  have hrhs : z ^ k * (1 + z)⁻¹ ^ (k + 1) = (1 + z)⁻¹ * (z / (1 + z)) ^ k := by
    rw [div_eq_mul_inv, mul_pow, pow_succ']
    ring
  rw [hrhs] at hmul
  refine hmul.congr_fun fun m => ?_
  have hneg : (-z) ^ m = (-1 : ℂ) ^ m * z ^ m := by rw [← mul_pow]; simp
  rw [hneg, pow_add]
  ring

/-- Euler transform identity on `‖z‖ < 1 / (1 + q)`. -/
private lemma euler_transform_on_small_ball (a : ℕ → ℝ) {C q : ℝ}
    (_hC : 0 < C) (hq0 : 0 < q) (hq1 : q < 1) (ha : ∀ k, |a k| ≤ C * q ^ k)
    {z : ℂ} (hz : ‖z‖ < 1 / (1 + q)) :
    (∑' n : ℕ, (bSeq a n : ℂ) * z ^ n) =
      (1 + z)⁻¹ * ∑' k : ℕ, (a k : ℂ) * (z / (1 + z)) ^ k := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by rw [div_lt_one (by linarith)]; linarith)
  have h1z_pos : 0 < 1 - ‖z‖ := by linarith
  have h1z_ne : 1 + z ≠ 0 := by
    intro h
    have : z = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, norm_neg, norm_one] at hz1
    exact lt_irrefl 1 hz1
  have hratio_lt : q * (‖z‖ / (1 - ‖z‖)) < 1 := by
    have hmul : ‖z‖ * (1 + q) < 1 := (lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + q)).mp hz
    rw [mul_div_assoc', div_lt_one h1z_pos]
    linarith
  -- Double sum `g (k, m) = a k * C(m + k, k) * (-1)^m * z^(m + k)` is summable!
  let g : ℕ × ℕ → ℂ := fun p =>
    (a p.1 : ℂ) * (((Nat.choose (p.2 + p.1) p.1 : ℕ) : ℂ) * (-1 : ℂ) ^ p.2 * z ^ (p.2 + p.1))
  have hnorm_sum : ∀ k : ℕ,
      HasSum (fun m : ℕ => ‖g (k, m)‖) (|a k| * ((1 - ‖z‖)⁻¹ * (‖z‖ / (1 - ‖z‖)) ^ k)) := by
    intro k
    have hpos_series := hasSum_inv_one_add_pow k (z := -(‖z‖ : ℂ)) (by simp [hz1])
    have hre := Complex.reCLM.hasSum hpos_series
    -- Use positive real version with `(-1)^m` stripped via `(-1)^k`
    have hpos_real :
        HasSum (fun m : ℕ => ((Nat.choose (m + k) k : ℕ) : ℝ) * ‖z‖ ^ (m + k))
          ((1 - ‖z‖)⁻¹ * (‖z‖ / (1 - ‖z‖)) ^ k) := by
      have hc := hre.mul_left ((-1 : ℝ) ^ k)
      simp only [Complex.reCLM_apply] at hc
      have hlhs : ∀ m : ℕ,
          (-1 : ℝ) ^ k * (((Nat.choose (m + k) k : ℕ) : ℂ) * (-1 : ℂ) ^ m *
            (-(‖z‖ : ℂ)) ^ (m + k)).re =
          ((Nat.choose (m + k) k : ℕ) : ℝ) * ‖z‖ ^ (m + k) := by
        intro m
        have h1 : (-(‖z‖ : ℂ)) ^ (m + k) = (((-1 : ℝ) ^ (m + k) * ‖z‖ ^ (m + k) : ℝ) : ℂ) := by
          rw [neg_eq_neg_one_mul, mul_pow]; push_cast; rfl
        have h2 : ((Nat.choose (m + k) k : ℕ) : ℂ) * (-1 : ℂ) ^ m * (-(‖z‖ : ℂ)) ^ (m + k) =
            ((((Nat.choose (m + k) k : ℕ) : ℝ) * (-1 : ℝ) ^ m *
              ((-1 : ℝ) ^ (m + k) * ‖z‖ ^ (m + k)) : ℝ) : ℂ) := by
          rw [h1]; push_cast; rfl
        rw [h2, Complex.ofReal_re]
        have hp : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + k)) = 1 := by
          rw [pow_add]
          calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ k))
              = ((-1 : ℝ) * (-1 : ℝ)) ^ k * ((-1 : ℝ) * (-1 : ℝ)) ^ m := by
                rw [mul_pow, mul_pow]; ring
            _ = 1 := by norm_num
        calc (-1 : ℝ) ^ k * (((Nat.choose (m + k) k : ℕ) : ℝ) * (-1 : ℝ) ^ m *
              ((-1 : ℝ) ^ (m + k) * ‖z‖ ^ (m + k)))
            = ((Nat.choose (m + k) k : ℕ) : ℝ) * ‖z‖ ^ (m + k) *
              ((-1 : ℝ) ^ k * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + k))) := by ring
          _ = ((Nat.choose (m + k) k : ℕ) : ℝ) * ‖z‖ ^ (m + k) := by rw [hp, mul_one]
      have hrhs : (-1 : ℝ) ^ k * ((1 + -(‖z‖ : ℂ))⁻¹ * (-(‖z‖ : ℂ) / (1 + -(‖z‖ : ℂ))) ^ k).re =
          (1 - ‖z‖)⁻¹ * (‖z‖ / (1 - ‖z‖)) ^ k := by
        have h1 : (1 + -(‖z‖ : ℂ))⁻¹ * (-(‖z‖ : ℂ) / (1 + -(‖z‖ : ℂ))) ^ k =
            (((1 - ‖z‖)⁻¹ * ((-1 : ℝ) ^ k * (‖z‖ / (1 - ‖z‖)) ^ k) : ℝ) : ℂ) := by
          have : (1 + -(‖z‖ : ℂ)) = ((1 - ‖z‖ : ℝ) : ℂ) := by push_cast; ring
          rw [this, div_eq_mul_inv, neg_mul, neg_eq_neg_one_mul, mul_pow]
          push_cast; ring
        rw [h1, Complex.ofReal_re]
        have : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℝ) ^ k * ((1 - ‖z‖)⁻¹ * ((-1 : ℝ) ^ k * (‖z‖ / (1 - ‖z‖)) ^ k))
            = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((1 - ‖z‖)⁻¹ * (‖z‖ / (1 - ‖z‖)) ^ k) := by ring
          _ = (1 - ‖z‖)⁻¹ * (‖z‖ / (1 - ‖z‖)) ^ k := by rw [this, one_mul]
      rw [hrhs] at hc
      exact hc.congr_fun fun m => (hlhs m).symm
    refine (hpos_real.mul_left |a k|).congr_fun fun m => ?_
    simp only [g, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
      norm_neg, norm_one, one_pow, mul_one]
  have houter_summ : Summable (fun k : ℕ => |a k| * ((1 - ‖z‖)⁻¹ * (‖z‖ / (1 - ‖z‖)) ^ k)) := by
    have hgeom := (summable_geometric_of_lt_one (by positivity) hratio_lt).mul_left (C * (1 - ‖z‖)⁻¹)
    refine hgeom.of_nonneg_of_le (fun _ => by positivity) fun k => ?_
    have hak := ha k
    rw [mul_pow]
    calc |a k| * ((1 - ‖z‖)⁻¹ * (‖z‖ / (1 - ‖z‖)) ^ k)
        ≤ (C * q ^ k) * ((1 - ‖z‖)⁻¹ * (‖z‖ / (1 - ‖z‖)) ^ k) := by gcongr
      _ = C * (1 - ‖z‖)⁻¹ * (q ^ k * (‖z‖ / (1 - ‖z‖)) ^ k) := by ring
  have hg_summ : Summable g := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun k => (hnorm_sum k).summable, ?_⟩
    exact houter_summ.congr fun k => ((hnorm_sum k).tsum_eq).symm
  -- Compute ∑' k, ∑' m, g (k, m) = RHS
  have hsum_km : (∑' k : ℕ, ∑' m : ℕ, g (k, m)) =
      (1 + z)⁻¹ * ∑' k : ℕ, (a k : ℂ) * (z / (1 + z)) ^ k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have h1 := ((hasSum_inv_one_add_pow k hz1).mul_left (a k : ℂ)).tsum_eq
    rw [h1]; ring
  -- Reindex `g` by `n = m + k`!
  have hsum_n : (∑' p : ℕ × ℕ, g p) = ∑' n : ℕ, (bSeq a n : ℂ) * z ^ n := by
    let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
      { toFun := fun ⟨n, k⟩ => (k.1, n - k.1)
        invFun := fun ⟨k, m⟩ => ⟨m + k, ⟨k, by omega⟩⟩
        left_inv := fun ⟨n, ⟨k, hk⟩⟩ => by
          have hnk : n - k + k = n := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)
          refine Sigma.ext hnk ?_
          dsimp only
          exact (Fin.heq_ext_iff (by rw [hnk])).mpr rfl
        right_inv := fun ⟨k, m⟩ => by simp }
    have hge : Summable (g ∘ e) := hg_summ.comp_injective e.injective
    rw [← e.tsum_eq g]
    change (∑' c : (Σ n : ℕ, Fin (n + 1)), (g ∘ e) c) = _
    rw [hge.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
    refine tsum_congr fun n => ?_
    rw [tsum_fintype]
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_eq_sum_range (fun k => g (k, n - k))]
    unfold bSeq
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [g, Nat.sub_add_cancel hkn]
    ring
  rw [← hsum_n, ← hsum_km, hg_summ.tsum_prod' (fun k => (hnorm_sum k).summable.of_norm)]

/-- `W = {z | 1 + z ≠ 0 ∧ ‖z / (1 + z)‖ < 1 / q}` is open. -/
private lemma isOpen_W {q : ℝ} :
    IsOpen {z : ℂ | 1 + z ≠ 0 ∧ ‖z / (1 + z)‖ < 1 / q} := by
  have h1 : IsOpen {z : ℂ | 1 + z ≠ 0} :=
    isOpen_ne.preimage (continuous_const.add continuous_id)
  have h2 : ContinuousOn (fun z : ℂ => ‖z / (1 + z)‖) {z : ℂ | 1 + z ≠ 0} :=
    (continuousOn_id.div (continuous_const.add continuous_id).continuousOn
      fun z hz => hz).norm
  exact h2.isOpen_inter_preimage h1 isOpen_Iio

/-- The intersection `Metric.ball 0 R ∩ W` is path-connected (hence preconnected) for `R > 0`. -/
private lemma isPreconnected_ball_inter_W {R q : ℝ} (hR : 0 < R) (hq0 : 0 < q) (hq1 : q < 1) :
    IsPreconnected (Metric.ball (0 : ℂ) R ∩ {z : ℂ | 1 + z ≠ 0 ∧ ‖z / (1 + z)‖ < 1 / q}) := by
  set U := Metric.ball (0 : ℂ) R ∩ {z : ℂ | 1 + z ≠ 0 ∧ ‖z / (1 + z)‖ < 1 / q}
  have h0 : (0 : ℂ) ∈ U := by
    refine ⟨by simp [hR], by norm_num, ?_⟩
    simp only [zero_div, norm_zero]
    exact div_pos zero_lt_one hq0
  -- Show every z ∈ U is joined to 0 by a path in U (first rotate arg to 0, then radial to 0)
  have hpath : IsPathConnected U := by
    refine ⟨0, h0, fun z hz => ?_⟩
    have hzR : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
    by_cases hz0 : z = 0
    · subst hz0; exact JoinedIn.refl h0
    · -- Path 1: rotate from z = ‖z‖ * exp(arg z * I) to ‖z‖ * 1
      let r : ℝ := ‖z‖
      let φ : ℝ := Complex.arg z
      have hrpos : 0 < r := norm_pos_iff.mpr hz0
      have hzeq : (r : ℂ) * Complex.exp (φ * Complex.I) = z := Complex.norm_mul_exp_arg_mul_I z
      have h1z_sq : ∀ θ : ℝ, ‖(1 : ℂ) + (r : ℂ) * Complex.exp (θ * Complex.I)‖ ^ 2 =
          1 + r ^ 2 + 2 * r * Real.cos θ := by
        intro θ
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add, add_zero]
        have hsc := Real.cos_sq_add_sin_sq θ
        nlinarith
      have hcos_mono : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.cos φ ≤ Real.cos (t * φ) := by
        intro t ht0 ht1
        have hφ_le : |φ| ≤ Real.pi := by
          rw [abs_le]
          exact ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
        have h1 : |t * φ| ≤ |φ| := by
          rw [abs_mul, abs_of_nonneg ht0]
          exact mul_le_of_le_one_left (abs_nonneg φ) ht1
        rw [← Real.cos_abs φ, ← Real.cos_abs (t * φ)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, le_trans h1 hφ_le⟩ ⟨abs_nonneg _, hφ_le⟩ h1
      have hrot_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (r : ℂ) * Complex.exp (((1 - t) * φ : ℝ) * Complex.I) ∈ U := by
        intro t ht
        set w : ℂ := (r : ℂ) * Complex.exp (((1 - t) * φ : ℝ) * Complex.I)
        have hwnorm : ‖w‖ = r := by
          dsimp only [w]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrpos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hwR : w ∈ Metric.ball (0 : ℂ) R := by
          rw [Metric.mem_ball, dist_zero_right, hwnorm]; exact hzR
        have hcos_ge : Real.cos φ ≤ Real.cos ((1 - t) * φ) :=
          hcos_mono (1 - t) (by linarith [ht.2]) (by linarith [ht.1])
        have hden_ge : ‖(1 : ℂ) + z‖ ^ 2 ≤ ‖(1 : ℂ) + w‖ ^ 2 := by
          rw [← hzeq, h1z_sq φ, h1z_sq ((1 - t) * φ)]
          nlinarith [hrpos]
        have h1zpos : 0 < ‖(1 : ℂ) + z‖ := norm_pos_iff.mpr hz.2.1
        have h1wpos : 0 < ‖(1 : ℂ) + w‖ := by nlinarith [norm_nonneg ((1 : ℂ) + w)]
        have hden_le : ‖(1 : ℂ) + z‖ ≤ ‖(1 : ℂ) + w‖ := by nlinarith
        have hw_ne : 1 + w ≠ 0 := norm_pos_iff.mp h1wpos
        refine ⟨hwR, hw_ne, ?_⟩
        rw [norm_div, hwnorm]
        calc r / ‖1 + w‖ ≤ r / ‖1 + z‖ := div_le_div_of_nonneg_left hrpos.le h1zpos hden_le
          _ = ‖z / (1 + z)‖ := by rw [norm_div]
          _ < 1 / q := hz.2.2
      have hj1 : JoinedIn U z (r : ℂ) := by
        refine ⟨⟨⟨fun t => (r : ℂ) * Complex.exp (((1 - (t : ℝ)) * φ : ℝ) * Complex.I), ?_⟩, ?_, ?_⟩, ?_⟩
        · exact continuous_const.mul (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp ((continuous_const.sub continuous_subtype_val).mul
              continuous_const)).mul continuous_const))
        · simp [hzeq]
        · simp
        · intro t; exact hrot_mem t t.2
      -- Path 2: radial segment from (r : ℂ) to 0
      have hj2 : JoinedIn U (r : ℂ) 0 := by
        refine ⟨⟨⟨fun t => (((1 - (t : ℝ)) * r : ℝ) : ℂ), ?_⟩, ?_, ?_⟩, ?_⟩
        · exact Complex.continuous_ofReal.comp
            ((continuous_const.sub continuous_subtype_val).mul continuous_const)
        · simp
        · simp
        · intro t
          dsimp only [Path.coe_mk_mk]
          set s : ℝ := (1 - (t : ℝ)) * r
          have hs0 : 0 ≤ s := mul_nonneg (by linarith [t.2.2]) hrpos.le
          have hsR : s < R := lt_of_le_of_lt (mul_le_of_le_one_left hrpos.le (by linarith [t.2.1])) hzR
          refine ⟨by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hs0]; exact hsR, ?_, ?_⟩
          · intro h
            have hre := congr_arg Complex.re h
            simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
            linarith
          · have h1s : (1 : ℂ) + (s : ℂ) = ((1 + s : ℝ) : ℂ) := by push_cast; rfl
            rw [h1s, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg hs0, abs_of_nonneg (by linarith)]
            have hlt1 : s / (1 + s) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            have h1lt : 1 < 1 / q := (one_lt_div hq0).mpr hq1
            exact lt_trans hlt1 h1lt
      exact (hj1.trans hj2).symm
  exact hpath.isConnected.isPreconnected

end EulerTransform

section MainProof

/-- Analytic continuation: `B_pow z = B_ext z` on `Metric.ball 0 R ∩ W`. -/
private lemma euler_continuation (a : ℕ → ℝ) {C q R : ℝ}
    (hC : 0 < C) (hq0 : 0 < q) (hq1 : q < 1) (ha : ∀ k : ℕ, |a k| ≤ C * q ^ k)
    (hRpos : 0 < R) (hBsumm : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => |bSeq a n| * r ^ n)) :
    ∀ z ∈ Metric.ball (0 : ℂ) R ∩ {z : ℂ | 1 + z ≠ 0 ∧ ‖z / (1 + z)‖ < 1 / q},
      (∑' n : ℕ, (bSeq a n : ℂ) * z ^ n) =
        (1 + z)⁻¹ * ∑' k : ℕ, (a k : ℂ) * (z / (1 + z)) ^ k := by
  let F : ℂ → ℂ := fun w => ∑' k : ℕ, (a k : ℂ) * w ^ k
  let B_pow : ℂ → ℂ := fun z => ∑' n : ℕ, (bSeq a n : ℂ) * z ^ n
  let B_ext : ℂ → ℂ := fun z => (1 + z)⁻¹ * F (z / (1 + z))
  let W : Set ℂ := {z : ℂ | 1 + z ≠ 0 ∧ ‖z / (1 + z)‖ < 1 / q}
  have hF_summ : ∀ r : ℝ, 0 ≤ r → r < 1 / q → Summable (fun k => ‖(a k : ℂ)‖ * r ^ k) := by
    intro r hr hrq
    have hqr : q * r < 1 := by
      have := (lt_div_iff₀ hq0).mp hrq
      linarith
    refine ((summable_geometric_of_lt_one (by positivity) hqr).mul_left C).of_nonneg_of_le
      (fun _ => by positivity) fun k => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, mul_pow]
    calc |a k| * r ^ k ≤ (C * q ^ k) * r ^ k := by gcongr; exact ha k
      _ = C * (q ^ k * r ^ k) := by ring
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 (1 / q)) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact (hasDerivAt_tsum_pow (fun k => (a k : ℂ)) hF_summ hw).differentiableAt.differentiableWithinAt
  have hBext_diff : DifferentiableOn ℂ B_ext W := by
    intro z hz
    have h1z : DifferentiableAt ℂ (fun w : ℂ => 1 + w) z := (differentiableAt_const 1).add differentiableAt_id
    have hinv : DifferentiableAt ℂ (fun w : ℂ => (1 + w)⁻¹) z := h1z.inv hz.1
    have hdiv : DifferentiableAt ℂ (fun w : ℂ => w / (1 + w)) z := differentiableAt_id.div h1z hz.1
    have hF_at : DifferentiableAt ℂ F (z / (1 + z)) :=
      hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_zero_right]; exact hz.2))
    exact (hinv.mul (hF_at.comp z hdiv)).differentiableWithinAt
  have hBpow_diff : DifferentiableOn ℂ B_pow (Metric.ball 0 R) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hsc : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => ‖(bSeq a n : ℂ)‖ * r ^ n) := by
      intro r hr hrR
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hBsumm r hr hrR
    exact (hasDerivAt_tsum_pow (fun n => (bSeq a n : ℂ)) hsc hz).differentiableAt.differentiableWithinAt
  let U : Set ℂ := Metric.ball (0 : ℂ) R ∩ W
  have hUopen : IsOpen U := Metric.isOpen_ball.inter isOpen_W
  have hUpre : IsPreconnected U := isPreconnected_ball_inter_W hRpos hq0 hq1
  have hBpow_an : AnalyticOnNhd ℂ B_pow U :=
    (hBpow_diff.mono Set.inter_subset_left).analyticOnNhd hUopen
  have hBext_an : AnalyticOnNhd ℂ B_ext U :=
    (hBext_diff.mono Set.inter_subset_right).analyticOnNhd hUopen
  have h0U : (0 : ℂ) ∈ U := by
    refine ⟨by simp [hRpos], by norm_num, ?_⟩
    simp only [zero_div, norm_zero]
    exact div_pos zero_lt_one hq0
  have hev : B_pow =ᶠ[𝓝 (0 : ℂ)] B_ext := by
    have hmin : 0 < min R (1 / (1 + q)) := lt_min hRpos (div_pos zero_lt_one (by linarith))
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball 0 (min R (1 / (1 + q))),
        Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hmin),
        fun z hz => ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact euler_transform_on_small_ball a hC hq0 hq1 ha (lt_of_lt_of_le hz (min_le_right _ _))
  exact hBpow_an.eqOn_of_preconnected_of_eventuallyEq hBext_an hUpre h0U hev

/-- Construct the entire multiplier `cCoeff` and non-decreasing weights `α` for finite radius `R`. -/
private lemma build_entire_multiplier (b : ℕ → ℝ) {R : ℝ} (hR_pos : 0 < R)
    (hBnot_summ : ∀ r' : ℝ, R < r' → ¬ Summable (fun n => |b n| * r' ^ n)) :
    ∃ (nSeq : ℕ → ℕ) (cCoeff : ℕ → ℝ) (α : ℕ → ℝ),
      StrictMono nSeq ∧
      (∀ k, 0 ≤ cCoeff k) ∧
      (∀ L : ℝ, 0 ≤ L → Summable (fun k : ℕ => cCoeff k * L ^ k)) ∧
      (∀ n, Summable (fun k : ℕ => cCoeff k * ((Nat.choose (n + k) k : ℕ) : ℝ))) ∧
      (∀ n, α n = ∑' k : ℕ, cCoeff k * ((Nat.choose (n + k) k : ℕ) : ℝ)) ∧
      (∀ n, 0 < α n) ∧
      Monotone α ∧
      (∀ᶠ j : ℕ in atTop, 1 ≤ α (nSeq j) * |b (nSeq j)| * R ^ (nSeq j)) := by
  have hlarge_b : ∀ j M : ℕ, ∃ n ≥ M,
      Real.exp (-((n : ℝ) / ((j + 2 : ℕ) : ℝ) ^ 2)) ≤ |b n| * R ^ n := by
    intro j M
    by_contra hno
    push Not at hno
    let ε : ℝ := 1 / (2 * ((j + 2 : ℕ) : ℝ) ^ 2)
    have hεpos : 0 < ε := by positivity
    let r' : ℝ := R * Real.exp ε
    have hr'gt : R < r' := by
      have h1 : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hεpos
      nlinarith
    apply hBnot_summ r' hr'gt
    rw [← summable_nat_add_iff M]
    have hgeom : Summable (fun m : ℕ => (Real.exp (-ε)) ^ (m + M)) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).comp_injective
        (add_left_injective M)
    refine hgeom.of_nonneg_of_le (fun _ => by positivity) fun m => ?_
    have hlt := hno (m + M) (Nat.le_add_left M m)
    have hpow : r' ^ (m + M) = R ^ (m + M) * Real.exp ((m + M : ℕ) * ε) := by
      simp only [r', mul_pow, ← Real.exp_nat_mul]
    rw [hpow, ← mul_assoc]
    calc |b (m + M)| * R ^ (m + M) * Real.exp ((m + M : ℕ) * ε)
        ≤ Real.exp (-(((m + M : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ) ^ 2)) *
            Real.exp ((m + M : ℕ) * ε) := by gcongr
      _ = Real.exp (-(((m + M : ℕ) : ℝ) * ε)) := by
          rw [← Real.exp_add]
          congr 1
          simp only [ε]
          ring
      _ = (Real.exp (-ε)) ^ (m + M) := by
          rw [← Real.exp_nat_mul]
          congr 1; ring
  let nextPair : ℕ → ℕ × ℕ := fun j =>
    Nat.rec
      (let n0 := Classical.choose (hlarge_b 0 8)
       (n0, n0 / 2))
      (fun i prev =>
       let M := max (prev.1 + 1) ((i + 3) * max (prev.2 + 1) ((i + 3) ^ 2))
       let ni := Classical.choose (hlarge_b (i + 1) M)
       (ni, ni / (i + 3)))
      j
  let nSeq : ℕ → ℕ := fun j => (nextPair j).1
  let kSeq : ℕ → ℕ := fun j => (nextPair j).2
  have hnSeq_spec : ∀ j : ℕ,
      Real.exp (-((nSeq j : ℝ) / ((j + 2 : ℕ) : ℝ) ^ 2)) ≤ |b (nSeq j)| * R ^ (nSeq j) := by
    intro j
    cases j with
    | zero => exact (Classical.choose_spec (hlarge_b 0 8)).2
    | succ i => exact (Classical.choose_spec (hlarge_b (i + 1) _)).2
  have hkSeq_eq : ∀ j : ℕ, kSeq j = nSeq j / (j + 2) := by
    intro j; cases j <;> rfl
  have hkSeq_pos : ∀ j : ℕ, 1 ≤ kSeq j := by
    intro j
    cases j with
    | zero =>
      have h := (Classical.choose_spec (hlarge_b 0 8)).1
      change Classical.choose (hlarge_b 0 8) / 2 ≥ 1
      omega
    | succ i =>
      have h := (Classical.choose_spec (hlarge_b (i + 1)
        (max ((nextPair i).1 + 1) ((i + 3) * max ((nextPair i).2 + 1) ((i + 3) ^ 2))))).1
      have hle : i + 3 ≤ Classical.choose (hlarge_b (i + 1)
        (max ((nextPair i).1 + 1) ((i + 3) * max ((nextPair i).2 + 1) ((i + 3) ^ 2)))) := by
        have : 1 ≤ max ((nextPair i).2 + 1) ((i + 3) ^ 2) := le_trans (by omega) (le_max_left _ _)
        nlinarith [le_max_right ((nextPair i).1 + 1) ((i + 3) * max ((nextPair i).2 + 1) ((i + 3) ^ 2))]
      change Classical.choose _ / (i + 3) ≥ 1
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hkSeq_strictMono : StrictMono kSeq := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    have h := (Classical.choose_spec (hlarge_b (i + 1)
      (max ((nextPair i).1 + 1) ((i + 3) * max ((nextPair i).2 + 1) ((i + 3) ^ 2))))).1
    have h1 : (i + 3) * (kSeq i + 1) ≤ nSeq (i + 1) := by
      have hm1 : kSeq i + 1 ≤ max (kSeq i + 1) ((i + 3) ^ 2) := le_max_left _ _
      have hm2 : (i + 3) * max (kSeq i + 1) ((i + 3) ^ 2) ≤ nSeq (i + 1) :=
        le_trans (le_max_right _ _) h
      exact le_trans (Nat.mul_le_mul_left (i + 3) hm1) hm2
    have h2 : kSeq i + 1 ≤ nSeq (i + 1) / (i + 3) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    rw [← hkSeq_eq (i + 1)] at h2
    omega
  have hnSeq_strictMono : StrictMono nSeq := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    have h := (Classical.choose_spec (hlarge_b (i + 1)
      (max ((nextPair i).1 + 1) ((i + 3) * max ((nextPair i).2 + 1) ((i + 3) ^ 2))))).1
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left _ _) h)
  have hkSeq_ge_sq : ∀ j : ℕ, 1 ≤ j → (j + 2) ^ 2 ≤ kSeq j := by
    intro j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have h := (Classical.choose_spec (hlarge_b (i + 1)
      (max ((nextPair i).1 + 1) ((i + 3) * max ((nextPair i).2 + 1) ((i + 3) ^ 2))))).1
    have h1 : (i + 3) * (i + 3) ^ 2 ≤ nSeq (i + 1) := by
      have hm1 : (i + 3) ^ 2 ≤ max ((nextPair i).2 + 1) ((i + 3) ^ 2) := le_max_right _ _
      exact le_trans (Nat.mul_le_mul_left (i + 3) hm1) (le_trans (le_max_right _ _) h)
    have h2 : (i + 3) ^ 2 ≤ nSeq (i + 1) / (i + 3) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    rw [← hkSeq_eq (i + 1)] at h2
    exact h2
  let cCoeff : ℕ → ℝ := fun k =>
    if k = 0 then 1
    else if h : ∃ j : ℕ, kSeq j = k then
      ((Classical.choose h + 2 : ℕ) : ℝ) ^ (-(k : ℝ) / 2)
    else 0
  have hcCoeff_nonneg : ∀ k, 0 ≤ cCoeff k := by
    intro k
    simp only [cCoeff]
    split_ifs with h0
    · norm_num
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · exact le_rfl
  have hcCoeff_zero : cCoeff 0 = 1 := by simp [cCoeff]
  have hcCoeff_at_kSeq : ∀ j : ℕ,
      cCoeff (kSeq j) = ((j + 2 : ℕ) : ℝ) ^ (-(kSeq j : ℝ) / 2) := by
    intro j
    have hk0 : kSeq j ≠ 0 := by have := hkSeq_pos j; omega
    have hex : ∃ i : ℕ, kSeq i = kSeq j := ⟨j, rfl⟩
    simp only [cCoeff, hk0, ↓reduceIte, dif_pos hex]
    have heq : Classical.choose hex = j := hkSeq_strictMono.injective (Classical.choose_spec hex)
    rw [heq]
  have hcCoeff_entire : ∀ L : ℝ, 0 ≤ L → Summable (fun k : ℕ => cCoeff k * L ^ k) := by
    intro L hL
    obtain ⟨J, hJ⟩ := exists_nat_gt ((2 * L) ^ 2)
    rw [← summable_nat_add_iff (kSeq J + 1)]
    refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 : ℝ) / 2 < 1)).comp_injective
      (add_left_injective (kSeq J + 1))).of_nonneg_of_le
      (fun m => mul_nonneg (hcCoeff_nonneg _) (pow_nonneg hL _)) fun m => ?_
    simp only [Function.comp_apply]
    let k := m + (kSeq J + 1)
    have hk0 : k ≠ 0 := by omega
    change cCoeff k * L ^ k ≤ (1 / 2 : ℝ) ^ k
    simp only [cCoeff, hk0, ↓reduceIte]
    split_ifs with hex
    · let j := Classical.choose hex
      have hjk : kSeq j = k := Classical.choose_spec hex
      have hjgt : J < j := by
        by_contra hle
        push Not at hle
        have := hkSeq_strictMono.monotone hle
        omega
      have hj2 : (2 * L) ^ 2 < ((j + 2 : ℕ) : ℝ) := by
        have : (J : ℝ) < ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : J < j + 2)
        linarith
      have hbase : ((j + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) * L ≤ 1 / 2 := by
        have hjpos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
        have hsqrt : 2 * L ≤ Real.sqrt ((j + 2 : ℕ) : ℝ) := by
          have := Real.sqrt_le_sqrt hj2.le
          rwa [Real.sqrt_sq (by linarith)] at this
        rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hjpos.le,
          ← Real.sqrt_eq_rpow]
        rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr hjpos)]
        linarith
      have hrpow : ((j + 2 : ℕ) : ℝ) ^ (-(k : ℝ) / 2) =
          (((j + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; ring
      rw [hrpow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase k
    · simp only [zero_mul]
      positivity
  let α : ℕ → ℝ := fun n => ∑' k : ℕ, cCoeff k * ((Nat.choose (n + k) k : ℕ) : ℝ)
  have hα_summ : ∀ n : ℕ, Summable (fun k : ℕ => cCoeff k * ((Nat.choose (n + k) k : ℕ) : ℝ)) := by
    intro n
    refine ((hcCoeff_entire 2 (by norm_num)).mul_left ((2 : ℝ) ^ n)).of_nonneg_of_le
      (fun k => mul_nonneg (hcCoeff_nonneg k) (Nat.cast_nonneg _)) fun k => ?_
    have hch : ((Nat.choose (n + k) k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + k) := by
      have hle : Nat.choose (n + k) k ≤ 2 ^ (n + k) :=
        le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega : k < n + k + 1))) (by rw [Nat.sum_range_choose])
      exact_mod_cast hle
    calc cCoeff k * ((Nat.choose (n + k) k : ℕ) : ℝ)
        ≤ cCoeff k * (2 : ℝ) ^ (n + k) := mul_le_mul_of_nonneg_left hch (hcCoeff_nonneg k)
      _ = (2 : ℝ) ^ n * (cCoeff k * (2 : ℝ) ^ k) := by rw [pow_add]; ring
  have hα_pos : ∀ n : ℕ, 0 < α n := by
    intro n
    have h0 : cCoeff 0 * ((Nat.choose (n + 0) 0 : ℕ) : ℝ) ≤ α n :=
      (hα_summ n).le_tsum 0 (fun k _ => mul_nonneg (hcCoeff_nonneg k) (Nat.cast_nonneg _))
    simp only [hcCoeff_zero, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
    linarith
  have hα_mono : Monotone α := by
    intro n₁ n₂ hle
    refine (hα_summ n₁).tsum_le_tsum (fun k => ?_) (hα_summ n₂)
    refine mul_le_mul_of_nonneg_left ?_ (hcCoeff_nonneg k)
    exact_mod_cast Nat.choose_le_choose k (Nat.add_le_add_right hle k)
  have hαb_ge_one : ∀ᶠ j : ℕ in atTop, 1 ≤ α (nSeq j) * |b (nSeq j)| * R ^ (nSeq j) := by
    filter_upwards [eventually_ge_atTop 10] with j hj
    let n := nSeq j
    let k := kSeq j
    have hk1 : 1 ≤ k := hkSeq_pos j
    have hkeq : k = n / (j + 2) := hkSeq_eq j
    have hksq : (j + 2) ^ 2 ≤ k := hkSeq_ge_sq j (by omega)
    have hkn_le : k * (j + 2) ≤ n := by rw [hkeq]; exact Nat.div_mul_le_self n (j + 2)
    have hn_lt : n < (k + 1) * (j + 2) := by
      rw [hkeq]
      have := Nat.lt_div_mul_add (a := n) (b := j + 2) (by omega)
      linarith
    have hα_lb : cCoeff k * ((Nat.choose (n + k) k : ℕ) : ℝ) ≤ α n :=
      (hα_summ n).le_tsum k (fun i _ => mul_nonneg (hcCoeff_nonneg i) (Nat.cast_nonneg _))
    have hch_lb : ((j + 2 : ℕ) : ℝ) ^ k ≤ ((Nat.choose (n + k) k : ℕ) : ℝ) := by
      have hdiv : ((j + 2 : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast (by linarith : (j + 2) * k ≤ n)
      exact le_trans (pow_le_pow_left₀ (by positivity) hdiv k) (choose_add_ge_div_pow n k hk1)
    have hα_lb2 : ((j + 2 : ℕ) : ℝ) ^ ((k : ℝ) / 2) ≤ α n := by
      have hjpos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
      have hmul : cCoeff k * ((j + 2 : ℕ) : ℝ) ^ k = ((j + 2 : ℕ) : ℝ) ^ ((k : ℝ) / 2) := by
        rw [hcCoeff_at_kSeq j, ← Real.rpow_natCast, ← Real.rpow_add hjpos]
        congr 1; ring
      rw [← hmul]
      exact le_trans (mul_le_mul_of_nonneg_left hch_lb (hcCoeff_nonneg k)) hα_lb
    have hj2_ge : (12 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 12 ≤ j + 2)
    have hlog_ge : (2 : ℝ) ≤ Real.log ((j + 2 : ℕ) : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have hexp2 : Real.exp 2 < 9 := by
        have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      linarith
    have hratio_exp : (n : ℝ) / ((j + 2 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) := by
      have hn_le : (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) := by
        exact_mod_cast hn_lt.le
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) ^ 2)]
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 2 * k)
      nlinarith [show (0 : ℝ) < ((j + 2 : ℕ) : ℝ) by positivity]
    have hexp_ge : 1 ≤ ((j + 2 : ℕ) : ℝ) ^ ((k : ℝ) / 2) *
        Real.exp (-((n : ℝ) / ((j + 2 : ℕ) : ℝ) ^ 2)) := by
      rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.one_le_exp_iff]
      have hkpos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    calc 1 ≤ ((j + 2 : ℕ) : ℝ) ^ ((k : ℝ) / 2) * Real.exp (-((n : ℝ) / ((j + 2 : ℕ) : ℝ) ^ 2)) :=
          hexp_ge
      _ ≤ α n * (|b n| * R ^ n) :=
          mul_le_mul hα_lb2 (hnSeq_spec j) (Real.exp_pos _).le (hα_pos n).le
      _ = α n * |b n| * R ^ n := by ring
  exact ⟨nSeq, cCoeff, α, hnSeq_strictMono, hcCoeff_nonneg, hcCoeff_entire, hα_summ,
    fun _ => rfl, hα_pos, hα_mono, hαb_ge_one⟩

/-- For an entire multiplier `cCoeff` and `α n = ∑' k, cCoeff k * C(n+k, k)`, `∑ |α n * b n| r^n`
still converges for every `0 ≤ r < R`. -/
private lemma alpha_summable_of_lt (b : ℕ → ℝ) (cCoeff α : ℕ → ℝ) {R : ℝ}
    (hBsumm : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => |b n| * r ^ n))
    (hcCoeff_nonneg : ∀ k, 0 ≤ cCoeff k)
    (hcCoeff_entire : ∀ L : ℝ, 0 ≤ L → Summable (fun k : ℕ => cCoeff k * L ^ k))
    (hα_summ : ∀ n, Summable (fun k : ℕ => cCoeff k * ((Nat.choose (n + k) k : ℕ) : ℝ)))
    (hα_def : ∀ n, α n = ∑' k : ℕ, cCoeff k * ((Nat.choose (n + k) k : ℕ) : ℝ))
    (hα_pos : ∀ n, 0 < α n) :
    ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => |α n * b n| * r ^ n) := by
  intro r hr hrR
  let r₂ : ℝ := (r + R) / 2
  have hr_lt : r < r₂ := by dsimp only [r₂]; linarith
  have hr2_lt : r₂ < R := by dsimp only [r₂]; linarith
  have hr2_pos : 0 < r₂ := lt_of_le_of_lt hr hr_lt
  have hs2 := hBsumm r₂ hr2_pos.le hr2_lt
  let t : ℝ := r / r₂
  have ht0 : 0 ≤ t := div_nonneg hr hr2_pos.le
  have ht1 : t < 1 := (div_lt_one hr2_pos).mpr hr_lt
  have h1t : 0 < 1 - t := by linarith
  let L : ℝ := (1 - t)⁻¹
  have hL0 : 0 ≤ L := inv_nonneg.mpr h1t.le
  have hch_t : ∀ n k : ℕ, ((Nat.choose (n + k) k : ℕ) : ℝ) * t ^ n ≤ (1 - t)⁻¹ * L ^ k := by
    intro n k
    have hpos_series := hasSum_inv_one_add_pow k (z := -(t : ℂ)) (by simp [abs_of_nonneg ht0, ht1])
    have hre := (Complex.reCLM.hasSum hpos_series).mul_left ((-1 : ℝ) ^ k)
    simp only [Complex.reCLM_apply] at hre
    have hsum_t : HasSum (fun m : ℕ => ((Nat.choose (m + k) k : ℕ) : ℝ) * t ^ (m + k))
        ((1 - t)⁻¹ * (t / (1 - t)) ^ k) := by
      have hlhs : ∀ m : ℕ,
          (-1 : ℝ) ^ k * (((Nat.choose (m + k) k : ℕ) : ℂ) * (-1 : ℂ) ^ m *
            (-(t : ℂ)) ^ (m + k)).re =
          ((Nat.choose (m + k) k : ℕ) : ℝ) * t ^ (m + k) := by
        intro m
        have h1 : (-(t : ℂ)) ^ (m + k) = (((-1 : ℝ) ^ (m + k) * t ^ (m + k) : ℝ) : ℂ) := by
          rw [neg_eq_neg_one_mul, mul_pow]; push_cast; rfl
        have h2 : ((Nat.choose (m + k) k : ℕ) : ℂ) * (-1 : ℂ) ^ m * (-(t : ℂ)) ^ (m + k) =
            ((((Nat.choose (m + k) k : ℕ) : ℝ) * (-1 : ℝ) ^ m *
              ((-1 : ℝ) ^ (m + k) * t ^ (m + k)) : ℝ) : ℂ) := by
          rw [h1]; push_cast; rfl
        rw [h2, Complex.ofReal_re]
        have hp : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + k)) = 1 := by
          rw [pow_add]
          calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ k))
              = ((-1 : ℝ) * (-1 : ℝ)) ^ k * ((-1 : ℝ) * (-1 : ℝ)) ^ m := by
                rw [mul_pow, mul_pow]; ring
            _ = 1 := by norm_num
        calc (-1 : ℝ) ^ k * (((Nat.choose (m + k) k : ℕ) : ℝ) * (-1 : ℝ) ^ m *
              ((-1 : ℝ) ^ (m + k) * t ^ (m + k)))
            = ((Nat.choose (m + k) k : ℕ) : ℝ) * t ^ (m + k) *
              ((-1 : ℝ) ^ k * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + k))) := by ring
          _ = ((Nat.choose (m + k) k : ℕ) : ℝ) * t ^ (m + k) := by rw [hp, mul_one]
      have hrhs : (-1 : ℝ) ^ k * ((1 + -(t : ℂ))⁻¹ * (-(t : ℂ) / (1 + -(t : ℂ))) ^ k).re =
          (1 - t)⁻¹ * (t / (1 - t)) ^ k := by
        have h1 : (1 + -(t : ℂ))⁻¹ * (-(t : ℂ) / (1 + -(t : ℂ))) ^ k =
            (((1 - t)⁻¹ * ((-1 : ℝ) ^ k * (t / (1 - t)) ^ k) : ℝ) : ℂ) := by
          have : (1 + -(t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
          rw [this, div_eq_mul_inv, neg_mul, neg_eq_neg_one_mul, mul_pow]
          push_cast; ring
        rw [h1, Complex.ofReal_re]
        have hp : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℝ) ^ k * ((1 - t)⁻¹ * ((-1 : ℝ) ^ k * (t / (1 - t)) ^ k))
            = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((1 - t)⁻¹ * (t / (1 - t)) ^ k) := by ring
          _ = (1 - t)⁻¹ * (t / (1 - t)) ^ k := by rw [hp, one_mul]
      rw [hrhs] at hre
      exact hre.congr_fun fun m => (hlhs m).symm
    by_cases ht0' : t = 0
    · rw [ht0']
      cases n with
      | zero =>
        simp only [Nat.zero_add, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, sub_zero,
          inv_one, one_mul]
        have hL1 : L = 1 := by simp only [L, ht0', sub_zero, inv_one]
        rw [hL1, one_pow]
      | succ n =>
        simp only [zero_pow (Nat.succ_ne_zero n), mul_zero]
        exact mul_nonneg (inv_nonneg.mpr (by linarith)) (pow_nonneg hL0 k)
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
      have hle : ((Nat.choose (n + k) k : ℕ) : ℝ) * t ^ (n + k) ≤ (1 - t)⁻¹ * (t / (1 - t)) ^ k := by
        have h1 := hsum_t.summable.le_tsum n (fun m _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _))
        rwa [hsum_t.tsum_eq] at h1
      have htk : 0 < t ^ k := pow_pos htpos k
      have h1 : ((Nat.choose (n + k) k : ℕ) : ℝ) * t ^ n * t ^ k ≤
          ((1 - t)⁻¹ * L ^ k) * t ^ k := by
        calc ((Nat.choose (n + k) k : ℕ) : ℝ) * t ^ n * t ^ k
            = ((Nat.choose (n + k) k : ℕ) : ℝ) * t ^ (n + k) := by rw [pow_add]; ring
          _ ≤ (1 - t)⁻¹ * (t / (1 - t)) ^ k := hle
          _ = ((1 - t)⁻¹ * L ^ k) * t ^ k := by
              simp only [L, div_eq_mul_inv, mul_pow]
              ring
      exact le_of_mul_le_mul_right h1 htk
  let M_t : ℝ := (1 - t)⁻¹ * ∑' k : ℕ, cCoeff k * L ^ k
  have hαt_le : ∀ n : ℕ, α n * t ^ n ≤ M_t := by
    intro n
    rw [hα_def n, ← tsum_mul_right]
    have hs_rhs : Summable (fun k : ℕ => cCoeff k * ((1 - t)⁻¹ * L ^ k)) := by
      have := (hcCoeff_entire L hL0).mul_left (1 - t)⁻¹
      refine this.congr fun k => ?_; ring
    have hle := ((hα_summ n).mul_right (t ^ n)).tsum_le_tsum (fun k => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hch_t n k) (hcCoeff_nonneg k)) hs_rhs
    have hts : (∑' k : ℕ, cCoeff k * ((1 - t)⁻¹ * L ^ k)) = M_t := by
      simp only [M_t, ← tsum_mul_left]
      refine tsum_congr fun k => ?_; ring
    linarith
  refine (hs2.mul_left M_t).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  rw [abs_mul, abs_of_pos (hα_pos n)]
  have hrpow : r ^ n = t ^ n * r₂ ^ n := by
    symm
    simp only [t, div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr2_pos.ne')]
  rw [hrpow]
  calc α n * |b n| * (t ^ n * r₂ ^ n) = (α n * t ^ n) * (|b n| * r₂ ^ n) := by ring
    _ ≤ M_t * (|b n| * r₂ ^ n) := mul_le_mul_of_nonneg_right (hαt_le n) (by positivity)

/-- Uniform bound for `H(z) = ∑' n, α n * b n * z ^ n` on the shifted disk
`Metric.ball 0 R ∩ Metric.closedBall (c : ℂ) (ρ₁ - τ)`. -/
private lemma uniform_bound_H_on_shifted_disk (a : ℕ → ℝ) (cCoeff α : ℕ → ℝ)
    {C q R δ β c ρ₁ τ : ℝ}
    (hC : 0 < C) (hq0 : 0 < q) (hq1 : q < 1) (ha : ∀ k : ℕ, |a k| ≤ C * q ^ k)
    (hR_pos : 0 < R)
    (hBsumm : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => |bSeq a n| * r ^ n))
    (hcCoeff_nonneg : ∀ k, 0 ≤ cCoeff k)
    (hcCoeff_entire : ∀ L : ℝ, 0 ≤ L → Summable (fun k : ℕ => cCoeff k * L ^ k))
    (hα_summ : ∀ n, Summable (fun k : ℕ => cCoeff k * ((Nat.choose (n + k) k : ℕ) : ℝ)))
    (hα_def : ∀ n, α n = ∑' k : ℕ, cCoeff k * ((Nat.choose (n + k) k : ℕ) : ℝ))
    (hα_pos : ∀ n, 0 < α n)
    (hα_summ_r : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => |α n * bSeq a n| * r ^ n))
    (hδ1 : δ ≤ R ^ 2 * (1 - q ^ 2) / 8)
    (hβ0 : 0 < β) (hβ1 : β < 1) (h2βR : 2 * β * R = 1 + δ)
    (hcpos : 0 < c) (hρ₁_eq : ρ₁ = R + β * c) (hτpos : 0 < τ) :
    ∃ M_H : ℝ, 0 ≤ M_H ∧ ∀ z : ℂ, ‖z‖ < R → ‖z - (c : ℂ)‖ ≤ ρ₁ - τ →
      ‖∑' n : ℕ, ((α n * bSeq a n : ℝ) : ℂ) * z ^ n‖ ≤ M_H := by
  let b : ℕ → ℝ := bSeq a
  let F : ℂ → ℂ := fun w => ∑' k : ℕ, (a k : ℂ) * w ^ k
  let B_pow : ℂ → ℂ := fun z => ∑' n : ℕ, (b n : ℂ) * z ^ n
  let B_ext : ℂ → ℂ := fun z => (1 + z)⁻¹ * F (z / (1 + z))
  let W : Set ℂ := {z : ℂ | 1 + z ≠ 0 ∧ ‖z / (1 + z)‖ < 1 / q}
  have hF_summ : ∀ r : ℝ, 0 ≤ r → r < 1 / q → Summable (fun k => ‖(a k : ℂ)‖ * r ^ k) := by
    intro r hr hrq
    have hqr : q * r < 1 := by
      have := (lt_div_iff₀ hq0).mp hrq
      linarith
    refine ((summable_geometric_of_lt_one (by positivity) hqr).mul_left C).of_nonneg_of_le
      (fun _ => by positivity) fun k => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, mul_pow]
    calc |a k| * r ^ k ≤ (C * q ^ k) * r ^ k := by gcongr; exact ha k
      _ = C * (q ^ k * r ^ k) := by ring
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 (1 / q)) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact (hasDerivAt_tsum_pow (fun k => (a k : ℂ)) hF_summ hw).differentiableAt.differentiableWithinAt
  have hBext_diff : DifferentiableOn ℂ B_ext W := by
    intro z hz
    have h1z : DifferentiableAt ℂ (fun w : ℂ => 1 + w) z := (differentiableAt_const 1).add differentiableAt_id
    have hinv : DifferentiableAt ℂ (fun w : ℂ => (1 + w)⁻¹) z := h1z.inv hz.1
    have hdiv : DifferentiableAt ℂ (fun w : ℂ => w / (1 + w)) z := differentiableAt_id.div h1z hz.1
    have hF_at : DifferentiableAt ℂ F (z / (1 + z)) :=
      hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_zero_right]; exact hz.2))
    exact (hinv.mul (hF_at.comp z hdiv)).differentiableWithinAt
  have hBpow_eq_Bext : ∀ z ∈ Metric.ball (0 : ℂ) R ∩ W, B_pow z = B_ext z :=
    euler_continuation a hC hq0 hq1 ha hR_pos hBsumm
  have hρ₁pos : 0 < ρ₁ := by nlinarith
  let B_comb : ℂ → ℂ := fun z => if z ∈ Metric.ball (0 : ℂ) R then B_pow z else B_ext z
  have hBcomb_eq_pow : ∀ z ∈ Metric.ball (0 : ℂ) R, B_comb z = B_pow z := fun z hz => by
    simp only [B_comb, if_pos hz]
  have hBcomb_eq_ext : ∀ z ∈ W, B_comb z = B_ext z := by
    intro z hz
    simp only [B_comb]
    split_ifs with h
    · exact hBpow_eq_Bext z ⟨h, hz⟩
    · rfl
  have hBcomb_diff : DifferentiableOn ℂ B_comb (Metric.ball (0 : ℂ) R ∪ W) := by
    intro z hz
    rcases hz with h1 | h2
    · have hBpow_at : DifferentiableAt ℂ B_pow z := by
        rw [Metric.mem_ball, dist_zero_right] at h1
        have hsc : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => ‖(b n : ℂ)‖ * r ^ n) := by
          intro r hr hrR; simpa only [Complex.norm_real, Real.norm_eq_abs] using hBsumm r hr hrR
        exact (hasDerivAt_tsum_pow (fun n => (b n : ℂ)) hsc h1).differentiableAt
      have heq : B_comb =ᶠ[𝓝 z] B_pow :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Metric.ball 0 R, Metric.isOpen_ball.mem_nhds h1, hBcomb_eq_pow⟩
      exact (hBpow_at.congr_of_eventuallyEq heq).differentiableWithinAt
    · have hBext_at : DifferentiableAt ℂ B_ext z :=
        hBext_diff.differentiableAt (isOpen_W.mem_nhds h2)
      have heq : B_comb =ᶠ[𝓝 z] B_ext :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨W, isOpen_W.mem_nhds h2, hBcomb_eq_ext⟩
      exact (hBext_at.congr_of_eventuallyEq heq).differentiableWithinAt
  have hdisk_sub : Metric.closedBall (c : ℂ) ρ₁ ⊆ Metric.ball (0 : ℂ) R ∪ W := by
    intro ζ hζ
    by_cases hlt : ‖ζ‖ < R
    · exact Or.inl (by rwa [Metric.mem_ball, dist_zero_right])
    · right
      push Not at hlt
      rw [Metric.mem_closedBall, dist_eq_norm] at hζ
      have hsq : ‖ζ - (c : ℂ)‖ ^ 2 ≤ ρ₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hζ 2
      have hexp : ‖ζ - (c : ℂ)‖ ^ 2 = ‖ζ‖ ^ 2 - 2 * c * ζ.re + c ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
        ring
      rw [hexp] at hsq
      have hre : -(1 + δ) < 2 * ζ.re := by
        have hR2 : R ^ 2 ≤ ‖ζ‖ ^ 2 := pow_le_pow_left₀ hR_pos.le hlt 2
        have hρsq : ρ₁ ^ 2 = R ^ 2 + 2 * β * c * R + β ^ 2 * c ^ 2 := by rw [hρ₁_eq]; ring
        have h1 : -2 * β * c * R + (1 - β ^ 2) * c ^ 2 ≤ 2 * c * ζ.re := by
          linarith only [hsq, hR2, hρsq]
        have h2 : 0 < (1 - β ^ 2) * c ^ 2 := by
          have : β ^ 2 < 1 := by nlinarith only [hβ0, hβ1]
          exact mul_pos (by linarith only [this]) (sq_pos_of_pos hcpos)
        have h3 : -2 * β * c * R < 2 * c * ζ.re := by linarith only [h1, h2]
        have h4 : -2 * β * R < 2 * ζ.re := by nlinarith only [h3, hcpos]
        linarith only [h4, h2βR]
      have h1ζ_sq : ‖(1 : ℂ) + ζ‖ ^ 2 = ‖ζ‖ ^ 2 + 1 + 2 * ζ.re := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
        ring
      have h1ζ_lb : q ^ 2 * ‖ζ‖ ^ 2 < ‖(1 : ℂ) + ζ‖ ^ 2 := by
        have hR2 : R ^ 2 ≤ ‖ζ‖ ^ 2 := pow_le_pow_left₀ hR_pos.le hlt 2
        have hq2 : 0 < 1 - q ^ 2 := by nlinarith only [hq0, hq1]
        nlinarith only [h1ζ_sq, hre, hδ1, hR2, hq2]
      have h1ζ_pos : 0 < ‖(1 : ℂ) + ζ‖ := by
        have hsq_pos : 0 < ‖(1 : ℂ) + ζ‖ ^ 2 := lt_of_le_of_lt (by positivity) h1ζ_lb
        nlinarith only [hsq_pos, norm_nonneg ((1 : ℂ) + ζ)]
      refine ⟨norm_pos_iff.mp h1ζ_pos, ?_⟩
      rw [norm_div, div_lt_div_iff₀ h1ζ_pos hq0, one_mul]
      have hsq_lt : (q * ‖ζ‖) ^ 2 < ‖(1 : ℂ) + ζ‖ ^ 2 := by rw [mul_pow]; exact h1ζ_lb
      nlinarith only [hsq_lt, h1ζ_pos, hq0, norm_nonneg ζ]
  have hBcomb_cont : ContinuousOn B_comb (Metric.closedBall (c : ℂ) ρ₁) :=
    (hBcomb_diff.mono hdisk_sub).continuousOn
  obtain ⟨M_B, hMB_spec⟩ := (isCompact_closedBall (c : ℂ) ρ₁).exists_bound_of_continuousOn hBcomb_cont
  let MB : ℝ := max M_B 1
  have hMB_pos : 0 < MB := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMB_le : ∀ ζ ∈ Metric.closedBall (c : ℂ) ρ₁, ‖B_comb ζ‖ ≤ MB := fun ζ hζ =>
    le_trans (hMB_spec ζ hζ) (le_max_left _ _)
  let L_cauchy : ℝ := (ρ₁ + c) / τ
  have hLc_nn : 0 ≤ L_cauchy := by positivity
  let M_H : ℝ := MB * ∑' k : ℕ, cCoeff k * L_cauchy ^ k
  have hMH_nn : 0 ≤ M_H := mul_nonneg hMB_pos.le
    (tsum_nonneg fun k => mul_nonneg (hcCoeff_nonneg k) (pow_nonneg hLc_nn k))
  refine ⟨M_H, hMH_nn, fun z hzR hzc => ?_⟩
  have hterm_k : ∀ k : ℕ,
      ‖∑' n : ℕ, ((Nat.choose (n + k) k : ℕ) : ℂ) * (b n : ℂ) * z ^ n‖ ≤
        MB * L_cauchy ^ k := by
    intro k
    have heq_ball : ∀ w ∈ Metric.ball (0 : ℂ) R,
        w ^ k * B_comb w = w ^ k * ∑' n : ℕ, (b n : ℂ) * w ^ n := fun w hw => by
      rw [hBcomb_eq_pow w hw]
    have hderiv_eq :
        iteratedDeriv k (fun w : ℂ => w ^ k * ∑' n : ℕ, (b n : ℂ) * w ^ n) z =
        iteratedDeriv k (fun w : ℂ => w ^ k * B_comb w) z := by
      symm
      refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
      exact Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball 0 R, Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hzR),
          heq_ball⟩
    rw [← inv_factorial_mul_iteratedDeriv_pow_mul b k hBsumm hzR, hderiv_eq]
    have hsub : Metric.closedBall z τ ⊆ Metric.closedBall (c : ℂ) ρ₁ := by
      intro ζ hζ
      rw [Metric.mem_closedBall] at hζ ⊢
      calc dist ζ (c : ℂ) ≤ dist ζ z + dist z (c : ℂ) := dist_triangle _ _ _
        _ ≤ τ + (ρ₁ - τ) := add_le_add hζ (by rwa [dist_eq_norm])
        _ = ρ₁ := by ring
    have hdiff_k : DiffContOnCl ℂ (fun w : ℂ => w ^ k * B_comb w) (Metric.ball z τ) := by
      have hd : DifferentiableOn ℂ (fun w : ℂ => w ^ k * B_comb w) (Metric.closedBall (c : ℂ) ρ₁) :=
        (differentiableOn_id.pow k).mul (hBcomb_diff.mono hdisk_sub)
      refine ⟨hd.mono (Set.Subset.trans Metric.ball_subset_closedBall hsub),
        hd.continuousOn.mono (Set.Subset.trans Metric.closure_ball_subset_closedBall hsub)⟩
    have hsphere_bound : ∀ ζ ∈ Metric.sphere z τ,
        ‖ζ ^ k * B_comb ζ‖ ≤ (ρ₁ + c) ^ k * MB := by
      intro ζ hζ
      have hζmem : ζ ∈ Metric.closedBall (c : ℂ) ρ₁ := hsub (Metric.sphere_subset_closedBall hζ)
      have hζnorm : ‖ζ‖ ≤ ρ₁ + c := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hζmem
        have h1 : ‖ζ‖ = ‖(ζ - (c : ℂ)) + (c : ℂ)‖ := by ring_nf
        rw [h1]
        calc ‖(ζ - (c : ℂ)) + (c : ℂ)‖ ≤ ‖ζ - (c : ℂ)‖ + ‖(c : ℂ)‖ := norm_add_le _ _
          _ ≤ ρ₁ + c := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos]
            linarith
      rw [norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg ζ) hζnorm k) (hMB_le ζ hζmem)
        (norm_nonneg _) (by positivity)
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hτpos hdiff_k hsphere_bound
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hfacpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    calc ((k.factorial : ℝ))⁻¹ * ‖iteratedDeriv k (fun w : ℂ => w ^ k * B_comb w) z‖
        ≤ ((k.factorial : ℝ))⁻¹ * ((k.factorial : ℝ) * ((ρ₁ + c) ^ k * MB) / τ ^ k) :=
          mul_le_mul_of_nonneg_left hcauchy (inv_nonneg.mpr hfacpos.le)
      _ = MB * L_cauchy ^ k := by
          dsimp only [L_cauchy]
          rw [div_pow, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hfacpos.ne', one_mul]
          ring
  let g : ℕ → ℕ → ℂ := fun n k =>
    (cCoeff k : ℂ) * ((Nat.choose (n + k) k : ℕ) : ℂ) * (b n : ℂ) * z ^ n
  have hg_summ : Summable (Function.uncurry g) := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    have hrow : ∀ n : ℕ,
        HasSum (fun k : ℕ => ‖g n k‖) (α n * |b n| * ‖z‖ ^ n) := by
      intro n
      have h1 := ((hα_summ n).hasSum.mul_right (|b n| * ‖z‖ ^ n))
      rw [← hα_def n, ← mul_assoc] at h1
      refine h1.congr_fun fun k => ?_
      simp only [g, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast, abs_of_nonneg (hcCoeff_nonneg k)]
      ring
    refine ⟨fun n => (hrow n).summable, ?_⟩
    have hs_z := hα_summ_r ‖z‖ (norm_nonneg z) hzR
    refine hs_z.congr fun n => ?_
    simp only [Function.uncurry_apply_pair]
    rw [(hrow n).tsum_eq, abs_mul, abs_of_pos (hα_pos n)]
  have hH_eq : (∑' n : ℕ, ((α n * b n : ℝ) : ℂ) * z ^ n) =
      ∑' k : ℕ, (cCoeff k : ℂ) * ∑' n : ℕ, ((Nat.choose (n + k) k : ℕ) : ℂ) * (b n : ℂ) * z ^ n := by
    have hlhs : ∀ n : ℕ, ((α n * b n : ℝ) : ℂ) * z ^ n = ∑' k : ℕ, g n k := by
      intro n
      have h1 : (α n : ℂ) = ∑' k : ℕ, (cCoeff k : ℂ) * ((Nat.choose (n + k) k : ℕ) : ℂ) := by
        rw [hα_def n]
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_natCast] using
          Complex.ofRealCLM.map_tsum (hα_summ n)
      push_cast
      rw [h1, ← tsum_mul_right, ← tsum_mul_right]
    have hrhs : ∀ k : ℕ,
        (cCoeff k : ℂ) * (∑' n : ℕ, ((Nat.choose (n + k) k : ℕ) : ℂ) * (b n : ℂ) * z ^ n) =
        ∑' n : ℕ, g n k := by
      intro k
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      simp only [g]; ring
    simp_rw [hlhs, hrhs]
    have hrow_s : ∀ n : ℕ, Summable (fun k : ℕ => g n k) := fun n => by
      have hinj : Function.Injective (fun k : ℕ => (n, k)) := fun _ _ h => (Prod.mk.inj h).2
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using hg_summ.comp_injective hinj
    have hcol_s : ∀ k : ℕ, Summable (fun n : ℕ => g n k) := fun k => by
      have hinj : Function.Injective (fun n : ℕ => (n, k)) := fun _ _ h => (Prod.mk.inj h).1
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using hg_summ.comp_injective hinj
    exact (hg_summ.tsum_comm' hrow_s hcol_s).symm
  rw [hH_eq]
  have hs_bound : Summable (fun k : ℕ => cCoeff k * (MB * L_cauchy ^ k)) := by
    have := (hcCoeff_entire L_cauchy hLc_nn).mul_left MB
    refine this.congr fun k => ?_; ring
  have hterm_le : ∀ k : ℕ,
      ‖(cCoeff k : ℂ) * ∑' n : ℕ, ((Nat.choose (n + k) k : ℕ) : ℂ) * (b n : ℂ) * z ^ n‖ ≤
        cCoeff k * (MB * L_cauchy ^ k) := fun k => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcCoeff_nonneg k)]
    exact mul_le_mul_of_nonneg_left (hterm_k k) (hcCoeff_nonneg k)
  have hnorm_summ : Summable (fun k : ℕ =>
      ‖(cCoeff k : ℂ) * ∑' n : ℕ, ((Nat.choose (n + k) k : ℕ) : ℂ) * (b n : ℂ) * z ^ n‖) :=
    hs_bound.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  calc ‖∑' k : ℕ, (cCoeff k : ℂ) * ∑' n : ℕ, ((Nat.choose (n + k) k : ℕ) : ℂ) * (b n : ℂ) * z ^ n‖
      ≤ ∑' k : ℕ, ‖(cCoeff k : ℂ) * ∑' n : ℕ, ((Nat.choose (n + k) k : ℕ) : ℂ) * (b n : ℂ) * z ^ n‖ :=
        norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' k : ℕ, cCoeff k * (MB * L_cauchy ^ k) :=
        hnorm_summ.tsum_le_tsum hterm_le hs_bound
    _ = M_H := by
        dsimp only [M_H]
        rw [← tsum_mul_left]
        refine tsum_congr fun k => ?_; ring

/-- Case 2 (finite convergence radius `1/2 < R < ∞`): single shifted disk + Cauchy estimate +
weighted Parseval contradiction. -/
private lemma case_finite_radius (a : ℕ → ℝ) {C q R : ℝ}
    (hC : 0 < C) (hq0 : 0 < q) (hq1 : q < 1) (ha : ∀ k : ℕ, |a k| ≤ C * q ^ k)
    (hall : ∀ n : ℕ, 0 ≤ bSeq a (n + 1) * (bSeq a (n + 1) + 2 * bSeq a n))
    (hR_gt_half : (1 : ℝ) / 2 < R)
    (hBsumm : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => |bSeq a n| * r ^ n))
    (hBnot_summ : ∀ r' : ℝ, R < r' → ¬ Summable (fun n => |bSeq a n| * r' ^ n)) :
    False := by
  let b : ℕ → ℝ := bSeq a
  have hR_pos : 0 < R := by linarith
  obtain ⟨nSeq, cCoeff, α, hnSeq_strictMono, hcCoeff_nonneg, hcCoeff_entire,
      hα_summ, hα_def, hα_pos, hα_mono, hαb_ge_one⟩ :=
    build_entire_multiplier b hR_pos hBnot_summ
  have hα_summ_r : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => |α n * b n| * r ^ n) :=
    alpha_summable_of_lt b cCoeff α hBsumm hcCoeff_nonneg hcCoeff_entire hα_summ hα_def hα_pos
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = min (R ^ 2 * (1 - q ^ 2) / 8) ((2 * R - 1) / 4) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ_def]
    refine lt_min ?_ ?_
    · have : 0 < 1 - q ^ 2 := by nlinarith
      positivity
    · linarith
  have hδ1 : δ ≤ R ^ 2 * (1 - q ^ 2) / 8 := hδ_def ▸ min_le_left _ _
  have hδ2 : δ ≤ (2 * R - 1) / 4 := hδ_def ▸ min_le_right _ _
  obtain ⟨β, hβ_def⟩ : ∃ x : ℝ, x = (1 + δ) / (2 * R) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ_def]; positivity
  have hβ1 : β < 1 := by
    rw [hβ_def, div_lt_one (by linarith)]
    linarith
  have h2βR : 2 * β * R = 1 + δ := by
    rw [hβ_def]; field_simp [hR_pos.ne']
  obtain ⟨c, hc_def⟩ : ∃ x : ℝ, x = min (R / 4) (δ / 8) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc_def]; exact lt_min (by linarith) (by linarith)
  have hcR : c ≤ R / 4 := hc_def ▸ min_le_left _ _
  have hcδ : c ≤ δ / 8 := hc_def ▸ min_le_right _ _
  obtain ⟨ρ₁, hρ₁_def⟩ : ∃ x : ℝ, x = R + β * c := ⟨_, rfl⟩
  have hρ₁pos : 0 < ρ₁ := by rw [hρ₁_def]; positivity
  obtain ⟨τ, hτ_def⟩ : ∃ x : ℝ, x = c * δ / (8 * ρ₁) := ⟨_, rfl⟩
  have hτpos : 0 < τ := by rw [hτ_def]; positivity
  have hτlt : τ < ρ₁ := by
    rw [hτ_def, div_lt_iff₀ (by positivity : 0 < 8 * ρ₁)]
    have h1 : c < ρ₁ := by linarith [mul_pos hβ0 hcpos]
    have h2 : δ < R := by linarith
    have h3 : R < ρ₁ := by linarith [mul_pos hβ0 hcpos]
    nlinarith
  obtain ⟨M_H, hMH_nn, hH_bound⟩ :=
    uniform_bound_H_on_shifted_disk a cCoeff α hC hq0 hq1 ha hR_pos hBsumm
      hcCoeff_nonneg hcCoeff_entire hα_summ hα_def hα_pos hα_summ_r
      hδ1 hβ0 hβ1 h2βR hcpos hρ₁_def hτpos
  -- Key Parseval bound for every r ∈ (0, R)
  have hparseval_ub : ∀ r : ℝ, 0 < r → r < R →
      (δ / 4) * ∑' n : ℕ, (α n * b n) ^ 2 * r ^ (2 * n) ≤ M_H ^ 2 * (1 + 2 * R + δ / 4) := by
    intro r hr hrR
    let d : ℕ → ℝ := fun n => α n * b n
    have hds : Summable (fun n => |d n| * r ^ n) := hα_summ_r r hr.le hrR
    have hpw := parseval_weighted d hr.le hds
    have hpp := parseval_plain d hr.le hds
    have hpw_nonneg : 0 ≤ d 0 ^ 2 +
        ∑' n : ℕ, (d (n + 1) ^ 2 + 2 * d (n + 1) * d n) * r ^ (2 * n + 2) := by
      refine add_nonneg (sq_nonneg _) (tsum_nonneg fun n => ?_)
      refine mul_nonneg ?_ (pow_nonneg hr.le _)
      have hterm : 0 ≤ α n * α (n + 1) * (b (n + 1) * (b (n + 1) + 2 * b n)) :=
        mul_nonneg (mul_nonneg (hα_pos n).le (hα_pos (n + 1)).le) (hall n)
      have hmono_n : α n ≤ α (n + 1) := hα_mono (Nat.le_succ n)
      have hpos_n1 : 0 < α (n + 1) := hα_pos (n + 1)
      simp only [d]
      nlinarith only [hterm, hmono_n, hpos_n1, sq_nonneg (b (n + 1))]
    rw [← hpw] at hpw_nonneg
    let H_val : ℝ → ℝ := fun θ =>
      ‖∑' n : ℕ, (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2
    have hpt : ∀ θ : ℝ,
        H_val θ * (1 + 2 * r * Real.cos θ) ≤
          M_H ^ 2 * (1 + 2 * R + δ / 4) - (δ / 4) * H_val θ := by
      intro θ
      by_cases hcos : -(δ / 4) ≤ 1 + 2 * r * Real.cos θ
      · let z : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)
        have hznorm : ‖z‖ = r := by
          dsimp only [z]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hzc_sq : ‖z - (c : ℂ)‖ ^ 2 ≤ (ρ₁ - τ) ^ 2 := by
          have h1 : ‖z - (c : ℂ)‖ ^ 2 = r ^ 2 - 2 * c * r * Real.cos θ + c ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp only [z, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero,
              Complex.sub_im, Complex.mul_im, add_zero]
            have hsc := Real.cos_sq_add_sin_sq θ
            nlinarith only [hsc]
          have h2 : -2 * c * r * Real.cos θ ≤ c * (1 + δ / 4) := by
            nlinarith only [hcpos, hcos]
          have h3 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR.le 2
          have h4 : c ^ 2 ≤ c * (δ / 8) := by nlinarith only [hcpos, hcδ]
          have h5 : ρ₁ ^ 2 ≥ R ^ 2 + c * (1 + δ) := by
            have h5eq : ρ₁ ^ 2 = R ^ 2 + 2 * β * c * R + β ^ 2 * c ^ 2 := by
              rw [hρ₁_def]; ring
            rw [h5eq]
            nlinarith only [h2βR, hcpos, sq_nonneg (β * c)]
          have h6 : 2 * ρ₁ * τ = c * δ / 4 := by
            rw [hτ_def]; field_simp [hρ₁pos.ne']; ring
          nlinarith only [h1, h2, h3, h4, h5, h6, sq_nonneg τ, hcpos, hδpos]
        have hzc : ‖z - (c : ℂ)‖ ≤ ρ₁ - τ := by
          nlinarith only [hzc_sq, norm_nonneg (z - (c : ℂ)), sub_pos.mpr hτlt]
        have hHle : H_val θ ≤ M_H ^ 2 := by
          have := hH_bound z (by rw [hznorm]; exact hrR) hzc
          exact pow_le_pow_left₀ (norm_nonneg _) this 2
        have hw_le : 1 + 2 * r * Real.cos θ + δ / 4 ≤ 1 + 2 * R + δ / 4 := by
          have hcl := Real.cos_le_one θ
          nlinarith only [hr, hrR, hcl]
        have hw_nn : 0 ≤ 1 + 2 * r * Real.cos θ + δ / 4 := by linarith only [hcos]
        nlinarith only [hHle, hw_le, hw_nn, sq_nonneg M_H]
      · push Not at hcos
        have hHnn : 0 ≤ H_val θ := sq_nonneg _
        have hMnn : 0 ≤ M_H ^ 2 * (1 + 2 * R + δ / 4) := by positivity
        nlinarith only [hcos, hHnn, hMnn]
    have hcont_H : Continuous (fun θ : ℝ =>
        ∑' n : ℕ, (d n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n) := by
      refine continuous_tsum (fun n => continuous_const.mul ((continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).pow n))
        hds fun n θ => ?_
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hr]
    have hint_H : IntervalIntegrable H_val volume 0 (2 * Real.pi) :=
      (hcont_H.norm.pow 2).intervalIntegrable _ _
    have hint_w : IntervalIntegrable (fun θ => H_val θ * (1 + 2 * r * Real.cos θ)) volume 0 (2 * Real.pi) :=
      ((hcont_H.norm.pow 2).mul
        (continuous_const.add (continuous_const.mul Real.continuous_cos))).intervalIntegrable _ _
    have hint_le := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      hint_w (intervalIntegrable_const.sub (hint_H.const_mul (δ / 4))) (fun θ _ => hpt θ)
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_H.const_mul (δ / 4)),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hrhs_simp :
        (2 * Real.pi)⁻¹ * (2 * Real.pi * (M_H ^ 2 * (1 + 2 * R + δ / 4)) -
          δ / 4 * ∫ θ in (0 : ℝ)..(2 * Real.pi), H_val θ) =
        M_H ^ 2 * (1 + 2 * R + δ / 4) -
          (δ / 4) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), H_val θ) := by
      field_simp [hpi]
    rw [hrhs_simp, hpp] at hmul
    linarith
  -- Contradict hparseval_ub using hαb_ge_one
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp hαb_ge_one
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / δ * (M_H ^ 2 * (1 + 2 * R + δ / 4)))
  let S_idx : Finset ℕ := (Finset.range K).image (fun i => nSeq (j₀ + i))
  have hcard : S_idx.card = K := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range K
    · intro i₁ i₂ h
      have := hnSeq_strictMono.injective h
      omega
  let Nmax : ℕ := nSeq (j₀ + K)
  have htend_pow : Tendsto (fun t : ℝ => t ^ (2 * Nmax)) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_pow (2 * Nmax)).continuousAt.tendsto (x := (1 : ℝ))
  have hev_half : ∀ᶠ t : ℝ in 𝓝 (1 : ℝ), (1 : ℝ) / 2 < t ^ (2 * Nmax) :=
    htend_pow.eventually (Ioi_mem_nhds (by norm_num))
  rw [Metric.eventually_nhds_iff] at hev_half
  obtain ⟨ε₁, hε₁pos, hε₁⟩ := hev_half
  let t₁ : ℝ := max (1 / 2) (1 - ε₁ / 2)
  have ht1_pos : 0 < t₁ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht1_lt1 : t₁ < 1 := max_lt (by norm_num) (by linarith)
  have ht1_dist : dist t₁ 1 < ε₁ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have : 1 - ε₁ / 2 ≤ t₁ := le_max_right _ _
    linarith
  have ht1_pow : (1 : ℝ) / 2 < t₁ ^ (2 * Nmax) := hε₁ ht1_dist
  let r : ℝ := t₁ * R
  have hr_pos : 0 < r := mul_pos ht1_pos hR_pos
  have hr_ltR : r < R := by dsimp only [r]; nlinarith only [ht1_lt1, hR_pos]
  have hds := hα_summ_r r hr_pos.le hr_ltR
  have hsq_summ : Summable (fun n => (α n * b n) ^ 2 * r ^ (2 * n)) := by
    let M_r := ∑' n : ℕ, |α n * b n| * r ^ n
    have h1 : Summable (fun n => (|α n * b n| * r ^ n) ^ 2) :=
      (hds.mul_left M_r).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => by
        have hle : |α n * b n| * r ^ n ≤ M_r :=
          hds.le_tsum n (fun _ _ => by positivity)
        rw [sq]
        exact mul_le_mul_of_nonneg_right hle (by positivity)
    refine h1.congr fun n => ?_
    rw [mul_pow, sq_abs, ← pow_mul, mul_comm n 2]
  have hsum_lb : (K : ℝ) / 2 ≤ ∑' n : ℕ, (α n * b n) ^ 2 * r ^ (2 * n) := by
    calc (K : ℝ) / 2 = ∑ _n ∈ S_idx, ((1 : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ ∑ n ∈ S_idx, (α n * b n) ^ 2 * r ^ (2 * n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_image] at hn
          obtain ⟨i, hi, rfl⟩ := hn
          have hiK : i < K := Finset.mem_range.mp hi
          have hnle : nSeq (j₀ + i) ≤ Nmax :=
            hnSeq_strictMono.monotone (by omega)
          have hge1 : 1 ≤ (α (nSeq (j₀ + i)) * |b (nSeq (j₀ + i))| * R ^ (nSeq (j₀ + i))) ^ 2 := by
            have h1 := hj₀ (j₀ + i) (Nat.le_add_right j₀ i)
            nlinarith only [h1]
          have hpow_ge : (1 : ℝ) / 2 ≤ t₁ ^ (2 * nSeq (j₀ + i)) := by
            exact le_trans ht1_pow.le
              (pow_le_pow_of_le_one ht1_pos.le ht1_lt1.le (by omega))
          have heq : (α (nSeq (j₀ + i)) * b (nSeq (j₀ + i))) ^ 2 * r ^ (2 * nSeq (j₀ + i)) =
              (α (nSeq (j₀ + i)) * |b (nSeq (j₀ + i))| * R ^ (nSeq (j₀ + i))) ^ 2 *
                t₁ ^ (2 * nSeq (j₀ + i)) := by
            simp only [r, mul_pow, sq_abs, ← pow_mul]
            have : 2 * nSeq (j₀ + i) = nSeq (j₀ + i) * 2 := mul_comm _ _
            rw [this]; ring
          rw [heq]
          nlinarith only [hge1, hpow_ge]
      _ ≤ ∑' n : ℕ, (α n * b n) ^ 2 * r ^ (2 * n) :=
          hsq_summ.sum_le_tsum S_idx (fun _ _ => by positivity)
  have hub := hparseval_ub r hr_pos hr_ltR
  have hcontra : M_H ^ 2 * (1 + 2 * R + δ / 4) < (δ / 4) * ((K : ℝ) / 2) := by
    have hK' : 8 / δ * (M_H ^ 2 * (1 + 2 * R + δ / 4)) < (K : ℝ) := hK
    have hmul := mul_lt_mul_of_pos_left hK' (by positivity : 0 < δ / 8)
    have hsimp : (δ / 8) * (8 / δ * (M_H ^ 2 * (1 + 2 * R + δ / 4))) =
        M_H ^ 2 * (1 + 2 * R + δ / 4) := by field_simp [hδpos.ne']
    linarith only [hmul, hsimp]
  nlinarith only [hub, hsum_lb, hcontra, hδpos]

/-- Case 1 (entire `B_pow`): large circle weighted Parseval contradicts `b 0 ≠ 0`. -/
private lemma case_entire (a : ℕ → ℝ) (ha0 : a 0 ≠ 0) {C q : ℝ}
    (hC : 0 < C) (hq0 : 0 < q) (hq1 : q < 1) (ha : ∀ k : ℕ, |a k| ≤ C * q ^ k)
    (hall : ∀ n : ℕ, 0 ≤ bSeq a (n + 1) * (bSeq a (n + 1) + 2 * bSeq a n))
    (hBsumm_all : ∀ r : ℝ, 0 ≤ r → Summable (fun n => |bSeq a n| * r ^ n)) :
    False := by
  let b : ℕ → ℝ := bSeq a
  have hb0 : b 0 = a 0 := by simp [b, bSeq]
  have hb0_ne : b 0 ≠ 0 := by rwa [hb0]
  let F : ℂ → ℂ := fun w => ∑' k : ℕ, (a k : ℂ) * w ^ k
  let B_pow : ℂ → ℂ := fun z => ∑' n : ℕ, (b n : ℂ) * z ^ n
  let B_ext : ℂ → ℂ := fun z => (1 + z)⁻¹ * F (z / (1 + z))
  let W : Set ℂ := {z : ℂ | 1 + z ≠ 0 ∧ ‖z / (1 + z)‖ < 1 / q}
  have ha1_summ : Summable (fun k : ℕ => |a k|) :=
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left C).of_nonneg_of_le
      (fun _ => abs_nonneg _) ha
  let M_F : ℝ := ∑' k : ℕ, |a k|
  have hMF_nn : 0 ≤ M_F := tsum_nonneg fun _ => abs_nonneg _
  let r : ℝ := max 1 (4 * M_F ^ 2 / (b 0 ^ 2) + 1)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hrpos : 0 < r := by linarith
  have hds := hBsumm_all r hrpos.le
  have hpw := parseval_weighted b hrpos.le hds
  have hpt : ∀ θ : ℝ,
      ‖∑' n : ℕ, (b n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 *
        (1 + 2 * r * Real.cos θ) ≤ M_F ^ 2 * (1 + 2 * r) / r ^ 2 := by
    intro θ
    by_cases hcos : 0 ≤ 1 + 2 * r * Real.cos θ
    · let z : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)
      have hznorm : ‖z‖ = r := by
        dsimp only [z]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1z_sq : ‖(1 : ℂ) + z‖ ^ 2 = r ^ 2 + (1 + 2 * r * Real.cos θ) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [z, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add, add_zero]
        have hsc := Real.cos_sq_add_sin_sq θ
        nlinarith
      have h1z_ge : r ≤ ‖(1 : ℂ) + z‖ := by nlinarith [norm_nonneg ((1 : ℂ) + z)]
      have h1z_ne : 1 + z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hrpos h1z_ge)
      have hw_le1 : ‖z / (1 + z)‖ ≤ 1 := by
        rw [norm_div, hznorm, div_le_one (lt_of_lt_of_le hrpos h1z_ge)]
        exact h1z_ge
      have hzW : z ∈ W := ⟨h1z_ne, lt_of_le_of_lt hw_le1 ((one_lt_div hq0).mpr hq1)⟩
      have hzB : B_pow z = B_ext z :=
        euler_continuation a hC hq0 hq1 ha (by linarith : (0 : ℝ) < r + 1)
          (fun r' hr' _ => hBsumm_all r' hr') z
          ⟨by rw [Metric.mem_ball, dist_zero_right, hznorm]; linarith, hzW⟩
      have hF_le : ‖F (z / (1 + z))‖ ≤ M_F := by
        have hs_w : Summable (fun k => ‖(a k : ℂ) * (z / (1 + z)) ^ k‖) :=
          ha1_summ.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hw_le1)
        calc ‖∑' k : ℕ, (a k : ℂ) * (z / (1 + z)) ^ k‖
            ≤ ∑' k : ℕ, ‖(a k : ℂ) * (z / (1 + z)) ^ k‖ := norm_tsum_le_tsum_norm hs_w
          _ ≤ ∑' k : ℕ, |a k| := hs_w.tsum_le_tsum (fun k => by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hw_le1))
              ha1_summ
      have hB_le : ‖B_pow z‖ ≤ M_F / r := by
        rw [hzB]
        simp only [B_ext, norm_mul, norm_inv]
        calc ‖1 + z‖⁻¹ * ‖F (z / (1 + z))‖ ≤ r⁻¹ * M_F :=
              mul_le_mul (inv_anti₀ hrpos h1z_ge) hF_le (norm_nonneg _) (inv_nonneg.mpr hrpos.le)
          _ = M_F / r := by ring
      have hB2_le : ‖B_pow z‖ ^ 2 ≤ M_F ^ 2 / r ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hB_le 2
        rwa [div_pow] at this
      have hcos_le : 1 + 2 * r * Real.cos θ ≤ 1 + 2 * r := by
        have := Real.cos_le_one θ; nlinarith
      calc ‖B_pow z‖ ^ 2 * (1 + 2 * r * Real.cos θ)
          ≤ (M_F ^ 2 / r ^ 2) * (1 + 2 * r) :=
            mul_le_mul hB2_le hcos_le hcos (by positivity)
        _ = M_F ^ 2 * (1 + 2 * r) / r ^ 2 := by ring
    · push Not at hcos
      have h1 : ‖∑' n : ℕ, (b n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 *
          (1 + 2 * r * Real.cos θ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hcos.le
      exact le_trans h1 (by positivity)
  have hcont : Continuous (fun θ : ℝ =>
      ‖∑' n : ℕ, (b n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2 *
        (1 + 2 * r * Real.cos θ)) := by
    have hc : Continuous (fun θ : ℝ =>
        ∑' n : ℕ, (b n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n) :=
      continuous_tsum (fun n => continuous_const.mul ((continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).pow n))
        hds fun n θ => by
          rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
            Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hrpos]
    exact (hc.norm.pow 2).mul (continuous_const.add (continuous_const.mul Real.continuous_cos))
  have hint_le := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi)) intervalIntegrable_const (fun θ _ => hpt θ)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hrhs_simp : (2 * Real.pi)⁻¹ * (2 * Real.pi * (M_F ^ 2 * (1 + 2 * r) / r ^ 2)) =
      M_F ^ 2 * (1 + 2 * r) / r ^ 2 := by field_simp [hpi]
  rw [hrhs_simp, hpw] at hmul
  have hlt_b0 : M_F ^ 2 * (1 + 2 * r) / r ^ 2 < b 0 ^ 2 := by
    have hb0_pos : 0 < b 0 ^ 2 := sq_pos_of_ne_zero hb0_ne
    rw [div_lt_iff₀ (sq_pos_of_pos hrpos)]
    have h1 : 1 + 2 * r ≤ 3 * r := by linarith
    have h2 : 4 * M_F ^ 2 / b 0 ^ 2 + 1 ≤ r := le_max_right _ _
    have h3 : 4 * M_F ^ 2 + b 0 ^ 2 ≤ b 0 ^ 2 * r := by
      have := (div_le_iff₀ hb0_pos).mp (by linarith : 4 * M_F ^ 2 / b 0 ^ 2 ≤ r - 1)
      linarith
    nlinarith [sq_nonneg M_F]
  have htsum_nn : 0 ≤ ∑' n : ℕ, (b (n + 1) ^ 2 + 2 * b (n + 1) * b n) * r ^ (2 * n + 2) :=
    tsum_nonneg fun n => by
      have h1 : b (n + 1) ^ 2 + 2 * b (n + 1) * b n = b (n + 1) * (b (n + 1) + 2 * b n) := by ring
      rw [h1]
      exact mul_nonneg (hall n) (pow_nonneg hrpos.le _)
  linarith

/-- Core contradiction: any exponentially decaying real sequence with `a 0 ≠ 0` has some `n`
with `bSeq a (n + 1) * (bSeq a (n + 1) + 2 * bSeq a n) < 0`. -/
private lemma exists_neg_of_exp_decay (a : ℕ → ℝ) (ha0 : a 0 ≠ 0)
    {C q : ℝ} (hC : 0 < C) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : ∀ k : ℕ, |a k| ≤ C * q ^ k) :
    ∃ n : ℕ, bSeq a (n + 1) * (bSeq a (n + 1) + 2 * bSeq a n) < 0 := by
  by_contra hall
  push Not at hall
  let S_b : Set ℝ := {r : ℝ | 0 ≤ r ∧ Summable (fun n => |bSeq a n| * r ^ n)}
  let r₀ : ℝ := (1 / 2 + 1 / (1 + q)) / 2
  have hhalf_lt : (1 : ℝ) / 2 < 1 / (1 + q) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hr0_gt_half : (1 : ℝ) / 2 < r₀ := by dsimp only [r₀]; linarith
  have hr0_lt : r₀ < 1 / (1 + q) := by dsimp only [r₀]; linarith
  have hr0_pos : 0 < r₀ := by linarith
  have hr0_mem : r₀ ∈ S_b := by
    refine ⟨hr0_pos.le, ?_⟩
    have hmul : (1 + q) * r₀ < 1 := by
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + q)).mp hr0_lt
      linarith
    refine ((summable_geometric_of_lt_one (by positivity) hmul).mul_left C).of_nonneg_of_le
      (fun _ => by positivity) fun n => ?_
    rw [mul_pow]
    calc |bSeq a n| * r₀ ^ n ≤ (C * (1 + q) ^ n) * r₀ ^ n :=
          mul_le_mul_of_nonneg_right (abs_bSeq_le a hC.le hq0.le ha n) (pow_nonneg hr0_pos.le n)
      _ = C * ((1 + q) ^ n * r₀ ^ n) := by ring
  by_cases hbdd : BddAbove S_b
  · let R : ℝ := sSup S_b
    have hR_ge_r0 : r₀ ≤ R := le_csSup hbdd hr0_mem
    have hR_gt_half : (1 : ℝ) / 2 < R := lt_of_lt_of_le hr0_gt_half hR_ge_r0
    have hBsumm : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => |bSeq a n| * r ^ n) := by
      intro r hr hrR
      obtain ⟨r', hr'S, hrr'⟩ := exists_lt_of_lt_csSup ⟨r₀, hr0_mem⟩ hrR
      refine hr'S.2.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrr'.le n) (abs_nonneg _)
    have hBnot_summ : ∀ r' : ℝ, R < r' → ¬ Summable (fun n => |bSeq a n| * r' ^ n) := by
      intro r' hr' hsum
      exact not_le.mpr hr' (le_csSup hbdd ⟨by linarith, hsum⟩)
    exact case_finite_radius a hC hq0 hq1 ha hall hR_gt_half hBsumm hBnot_summ
  · have hBsumm_all : ∀ r : ℝ, 0 ≤ r → Summable (fun n => |bSeq a n| * r ^ n) := by
      intro r hr
      have hnot : ¬ (∀ x ∈ S_b, x ≤ r) := fun h => hbdd ⟨r, h⟩
      push Not at hnot
      obtain ⟨r', hr'S, hrr'⟩ := hnot
      refine hr'S.2.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrr'.le n) (abs_nonneg _)
    exact case_entire a ha0 hC hq0 hq1 ha hall hBsumm_all

end MainProof

end MO171394Proof

theorem OMA.solution : type_of% @OMA.S_mo_171394.main := by
  intro a hpos hunim hlc
  rcases hunim with ⟨m, hinc, hdec⟩
  by_cases hm : m = 0
  · subst hm
    refine ⟨0, ?_⟩
    simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      Nat.sub_self, pow_zero, one_mul, mul_one, zero_add]
    have h0 := hpos 0
    have h1 := hpos 1
    have hlt := hdec 0 le_rfl
    nlinarith
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    obtain ⟨C, hC, q, hq0, hq1, ha⟩ :=
      MO171394Proof.exp_decay_of_unimodal_logConcave a hpos m hm1 hdec hlc
    obtain ⟨n, hn⟩ := MO171394Proof.exists_neg_of_exp_decay a (hpos 0).ne' hC hq0 hq1 ha
    refine ⟨n, ?_⟩
    rw [MO171394Proof.sum_diff_eq_bSeq_succ, MO171394Proof.sum_add_eq_bSeq_succ_add_two]
    exact hn
