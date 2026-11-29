import OMAStatements.S_oeis_a350249
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Proof of OEIS A350249 Asymptotic (Kotesovec's Conjecture)

We prove that the constant term `a n` of
`P n = ∏ k ∈ Finset.Icc 1 n, (T (k^2) + 1 + T (-k^2))`
satisfies `a n ~ √5 * 3^(n + 1/2) / (2 * √π * n^(5/2))` as `n → ∞`.

## Proof Outline
1. **Fourier integral representation:** Evaluating `P n` at `e^(i θ)` and integrating
   the real part over `[0, π]` gives `(a n : ℝ) / 3^n = (1 / π) * ∫ θ in 0..π, F n θ`,
   where `F n θ = ∏ k ∈ Icc 1 n, (1 + 2 cos(k^2 θ)) / 3`.
2. **Pointwise exponential bound:** For all `t : ℝ`,
   `|(1 + 2 cos t) / 3| ≤ exp(-(2/9) (1 - cos t))`, so `|F n θ| ≤ exp(-(2/9) S n θ)`
   where `S n θ = ∑ k ∈ Icc 1 n, (1 - cos(k^2 θ))`.
3. **Uniform tail decay on `[δ_n, π]` (`δ_n = n^(-11/5)`):**
   Splitting `[δ_n, π]` into four regions (`[δ_n, π/n^2]`, `[π/n^2, π/n]`,
   `[π/n, π - π/n]`, `[π - π/n, π]`) and using `1 - cos(a - b) ≤ 2((1 - cos a) + (1 - cos b))`
   together with the Dirichlet kernel identity on the middle region gives
   `S n θ ≥ √n / 80` uniformly on `[δ_n, π]` for all `n ≥ 100`.
   Thus the tail integral is `O(exp(-√n / 360)) = o(n^(-5/2))`.
4. **Gaussian peak on `[0, δ_n]`:**
   Taylor bounds `1 - t^2/2 ≤ cos t ≤ 1 - t^2/2 + t^4/24` and `∑_{k=1}^n k^4 = n^5/5 + O(n^4)`
   sandwich `F n θ` between `exp(-(1 + 3ε) n^5 θ^2 / 15)` and `exp(-(1 - ε) n^5 θ^2 / 15)`
   on `[0, δ_n]`. Substituting `u = √(c n^5 / 15) θ` and letting `n → ∞`, then `ε → 0`,
   yields `n^(5/2) * (a n : ℝ) / 3^n → √15 / (2 √π)`.
-/

namespace OMA.S_oeis_a350249_Proof

open OMA.S_oeis_a350249 LaurentPolynomial Filter Asymptotics Topology MeasureTheory Set

/-! ### Section 1: Fourier integral representation -/

/-- Normalized cosine product integrand on `[0, π]`. -/
noncomputable def F (n : ℕ) (θ : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, ((1 + 2 * Real.cos ((k : ℝ) ^ 2 * θ)) / 3)

/-- Sum of `1 - cos(k^2 θ)` controlling the exponential decay of `|F n θ|`. -/
noncomputable def S (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (1 - Real.cos ((k : ℝ) ^ 2 * θ))

/-- Cutoff between the Gaussian peak and the exponentially decaying tail. -/
noncomputable def δ (n : ℕ) : ℝ := (n : ℝ) ^ (-(11 : ℝ) / 5)

lemma continuous_F (n : ℕ) : Continuous (F n) := by
  unfold F
  fun_prop

private noncomputable def expHom (θ : ℝ) : Multiplicative ℤ →* ℂ where
  toFun m := Complex.exp (((Multiplicative.toAdd m : ℤ) : ℂ) * Complex.I * (θ : ℂ))
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Int.cast_add, add_mul, Complex.exp_add]

private lemma lift_P_eq (n : ℕ) (θ : ℝ) :
    AddMonoidAlgebra.lift ℤ ℂ ℤ (expHom θ) (P n) =
      (((3 : ℝ) ^ n * F n θ : ℝ) : ℂ) := by
  unfold P F
  rw [map_prod]
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      AddMonoidAlgebra.lift ℤ ℂ ℤ (expHom θ)
        (T ((k : ℤ) ^ 2) + 1 + T (-((k : ℤ) ^ 2))) =
        ((1 + 2 * Real.cos ((k : ℝ) ^ 2 * θ) : ℝ) : ℂ) := by
    intro k _
    simp only [map_add, map_one, T, AddMonoidAlgebra.lift_single, one_zsmul, expHom,
      MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    have h1 : (((k : ℤ) ^ 2 : ℤ) : ℂ) * Complex.I * (θ : ℂ) =
        (((k : ℝ) ^ 2 * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : ((-((k : ℤ) ^ 2) : ℤ) : ℂ) * Complex.I * (θ : ℂ) =
        -((((k : ℝ) ^ 2 * θ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, h2]
    have hcos : Complex.exp ((((k : ℝ) ^ 2 * θ : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-((((k : ℝ) ^ 2 * θ : ℝ) : ℂ) * Complex.I)) =
        2 * Complex.cos (((k : ℝ) ^ 2 * θ : ℝ) : ℂ) := by
      rw [Complex.cos]; ring
    rw [← Complex.ofReal_cos] at hcos
    rw [show ((1 + 2 * Real.cos ((k : ℝ) ^ 2 * θ) : ℝ) : ℂ) =
      1 + 2 * (Real.cos ((k : ℝ) ^ 2 * θ) : ℂ) by push_cast; rfl]
    linear_combination hcos
  rw [Finset.prod_congr rfl hterm]
  rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc]
  have hcard : n + 1 - 1 = n := by omega
  rw [hcard]
  have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ h3]
  push_cast
  rfl

private lemma re_lift_P_eq (n : ℕ) (θ : ℝ) :
    (3 : ℝ) ^ n * F n θ =
      ∑ m ∈ (AddMonoidAlgebra.coeff (P n)).support, ((AddMonoidAlgebra.coeff (P n) m : ℤ) : ℝ) *
        Real.cos ((m : ℝ) * θ) := by
  have h := congr_arg Complex.re (lift_P_eq n θ)
  rw [Complex.ofReal_re] at h
  rw [← h]
  rw [AddMonoidAlgebra.lift_apply, Finsupp.sum]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro m _
  simp only [expHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zsmul_eq_mul]
  have harg : (m : ℂ) * Complex.I * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, zero_mul, add_zero]

private lemma integral_cos_int_mul_zero_pi (m : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ) = if m = 0 then Real.pi else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => Real.sin ((m : ℝ) * t) / (m : ℝ))
          (Real.cos ((m : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t => (m : ℝ) * t) (m : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
      have h2 := (Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ h1
      have h3 := h2.div_const (m : ℝ)
      simpa [mul_div_cancel_right₀ _ hm'] using h3
    have hint : IntervalIntegrable (fun θ => Real.cos ((m : ℝ) * θ)) volume 0 Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    rw [mul_zero, Real.sin_zero, zero_div, sub_zero, Real.sin_int_mul_pi, zero_div]

lemma a_div_three_pow_eq_integral (n : ℕ) :
    (a n : ℝ) / (3 : ℝ) ^ n = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, F n θ := by
  have hint_eq : ∫ θ in (0 : ℝ)..Real.pi, ((3 : ℝ) ^ n * F n θ) =
      (a n : ℝ) * Real.pi := by
    simp_rw [re_lift_P_eq]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_cos_int_mul_zero_pi]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
      split_ifs with h0
      · rfl
      · have hzero : AddMonoidAlgebra.coeff (P n) 0 = 0 :=
          Finsupp.notMem_support_iff.mp h0
        unfold a
        rw [hzero]
        simp
    · intro m _
      exact Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  rw [intervalIntegral.integral_const_mul] at hint_eq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpi, h3]
  linarith

/-! ### Section 2: Pointwise exponential bound and trig inequalities -/

lemma abs_one_add_two_cos_div_three_le_exp (t : ℝ) :
    |(1 + 2 * Real.cos t) / 3| ≤ Real.exp (-(2 / 9) * (1 - Real.cos t)) := by
  have hsq : ((1 + 2 * Real.cos t) / 3) ^ 2 =
      1 - (4 / 9) * (1 - Real.cos t) * (2 + Real.cos t) := by ring
  have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
  have hneg_le : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have h1 : 1 - (4 / 9) * (1 - Real.cos t) * (2 + Real.cos t) ≤
      1 - (4 / 9) * (1 - Real.cos t) := by
    nlinarith
  have h2 : 1 - (4 / 9) * (1 - Real.cos t) ≤ Real.exp (-(4 / 9) * (1 - Real.cos t)) := by
    have := Real.add_one_le_exp (-(4 / 9) * (1 - Real.cos t))
    linarith
  have h3 : ((1 + 2 * Real.cos t) / 3) ^ 2 ≤ (Real.exp (-(2 / 9) * (1 - Real.cos t))) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have harg : (2 : ℕ) * (-(2 / 9) * (1 - Real.cos t)) = -(4 / 9) * (1 - Real.cos t) := by
      push_cast; ring
    rw [harg]
    linarith
  have hpos : 0 ≤ Real.exp (-(2 / 9) * (1 - Real.cos t)) := (Real.exp_pos _).le
  nlinarith [sq_abs ((1 + 2 * Real.cos t) / 3)]

lemma abs_F_le_exp_neg_S (n : ℕ) (θ : ℝ) :
    |F n θ| ≤ Real.exp (-(2 / 9) * S n θ) := by
  unfold F S
  rw [Finset.abs_prod, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) ?_
  intro k _
  exact abs_one_add_two_cos_div_three_le_exp ((k : ℝ) ^ 2 * θ)

lemma one_sub_cos_sub_le (a b : ℝ) :
    1 - Real.cos (a - b) ≤ 2 * ((1 - Real.cos a) + (1 - Real.cos b)) := by
  have hhalf : ∀ x : ℝ, 1 - Real.cos x = 2 * (Real.sin (x / 2)) ^ 2 := by
    intro x
    have h := Real.cos_two_mul' (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [hhalf (a - b), hhalf a, hhalf b]
  have hsub : Real.sin ((a - b) / 2) =
      Real.sin (a / 2) * Real.cos (b / 2) - Real.cos (a / 2) * Real.sin (b / 2) := by
    have : (a - b) / 2 = a / 2 - b / 2 := by ring
    rw [this, Real.sin_sub]
  have habs : |Real.sin ((a - b) / 2)| ≤ |Real.sin (a / 2)| + |Real.sin (b / 2)| := by
    rw [hsub]
    calc |Real.sin (a / 2) * Real.cos (b / 2) - Real.cos (a / 2) * Real.sin (b / 2)|
        ≤ |Real.sin (a / 2) * Real.cos (b / 2)| + |Real.cos (a / 2) * Real.sin (b / 2)| :=
          abs_sub _ _
      _ = |Real.sin (a / 2)| * |Real.cos (b / 2)| + |Real.cos (a / 2)| * |Real.sin (b / 2)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (a / 2)| * 1 + 1 * |Real.sin (b / 2)| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ = |Real.sin (a / 2)| + |Real.sin (b / 2)| := by ring
  have hsq1 : (Real.sin ((a - b) / 2)) ^ 2 ≤ (|Real.sin (a / 2)| + |Real.sin (b / 2)|) ^ 2 := by
    rw [← sq_abs (Real.sin ((a - b) / 2))]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsq2 : (|Real.sin (a / 2)| + |Real.sin (b / 2)|) ^ 2 ≤
      2 * ((Real.sin (a / 2)) ^ 2 + (Real.sin (b / 2)) ^ 2) := by
    nlinarith [sq_nonneg (|Real.sin (a / 2)| - |Real.sin (b / 2)|),
      sq_abs (Real.sin (a / 2)), sq_abs (Real.sin (b / 2))]
  linarith

lemma one_sub_cos_ge_sq {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    2 / Real.pi ^ 2 * t ^ 2 ≤ 1 - Real.cos t := by
  have hhalf : 1 - Real.cos t = 2 * (Real.sin (t / 2)) ^ 2 := by
    have h := Real.cos_two_mul' (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at h
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  rw [hhalf]
  have hsin : 2 / Real.pi * (t / 2) ≤ Real.sin (t / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hsq : (2 / Real.pi * (t / 2)) ^ 2 ≤ (Real.sin (t / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq : 2 * (2 / Real.pi * (t / 2)) ^ 2 = 2 / Real.pi ^ 2 * t ^ 2 := by
    field_simp [hpi]
  linarith

/-! ### Section 3: Fourth-power sum identity and bounds -/

lemma sum_pow_four_formula (M : ℕ) :
    30 * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 4 =
      (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) *
        (3 * (M : ℝ) ^ 2 + 3 * (M : ℝ) - 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem, mul_add, ih]
    push_cast
    ring

lemma sum_pow_four_ge (M : ℕ) :
    (M : ℝ) ^ 5 / 5 ≤ ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 4 := by
  have h := sum_pow_four_formula M
  cases M with
  | zero => simp
  | succ m =>
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hdiff : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) *
        (2 * ((m + 1 : ℕ) : ℝ) + 1) *
        (3 * ((m + 1 : ℕ) : ℝ) ^ 2 + 3 * ((m + 1 : ℕ) : ℝ) - 1) -
        6 * ((m + 1 : ℕ) : ℝ) ^ 5 =
        ((m + 1 : ℕ) : ℝ) * (15 * ((m + 1 : ℕ) : ℝ) ^ 3 +
          10 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1) := by ring
    have hpos : 0 ≤ ((m + 1 : ℕ) : ℝ) * (15 * ((m + 1 : ℕ) : ℝ) ^ 3 +
        10 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1) := by nlinarith
    linarith

lemma sum_pow_four_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 4 ≤ (M : ℝ) ^ 5 / 5 + (M : ℝ) ^ 4 := by
  have h := sum_pow_four_formula M
  cases M with
  | zero => simp
  | succ m =>
    set x : ℝ := ((m + 1 : ℕ) : ℝ)
    have hx : (1 : ℝ) ≤ x := by simp only [x]; exact_mod_cast (by omega : 1 ≤ m + 1)
    have hdiff : 6 * x ^ 5 + 30 * x ^ 4 -
        x * (x + 1) * (2 * x + 1) * (3 * x ^ 2 + 3 * x - 1) =
        x * (x ^ 2 * (15 * x - 10) + 1) := by ring
    have h1 : 0 ≤ x ^ 2 * (15 * x - 10) := mul_nonneg (sq_nonneg x) (by linarith)
    have hpos : 0 ≤ x * (x ^ 2 * (15 * x - 10) + 1) := mul_nonneg (by linarith) (by linarith)
    linarith

/-! ### Section 4: Uniform lower bound on `S n θ` across `[δ n, π]` -/

private lemma S_ge_on_regionA {n : ℕ} (hn : 100 ≤ n) {θ : ℝ}
    (hθ1 : δ n ≤ θ) (hθ2 : θ ≤ Real.pi / (n : ℝ) ^ 2) :
    Real.sqrt n / 80 ≤ S n θ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hδ_pos : 0 ≤ δ n := Real.rpow_nonneg hn_pos.le _
  have hθ0 : 0 ≤ θ := le_trans hδ_pos hθ1
  have hS : ∑ k ∈ Finset.Icc 1 n, (2 / Real.pi ^ 2 * ((k : ℝ) ^ 2 * θ) ^ 2) ≤ S n θ := by
    unfold S
    refine Finset.sum_le_sum ?_
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
    have hkt0 : 0 ≤ (k : ℝ) ^ 2 * θ := by positivity
    have hktpi : (k : ℝ) ^ 2 * θ ≤ Real.pi := by
      calc (k : ℝ) ^ 2 * θ ≤ (n : ℝ) ^ 2 * θ := by gcongr
        _ ≤ (n : ℝ) ^ 2 * (Real.pi / (n : ℝ) ^ 2) := by gcongr
        _ = Real.pi := by field_simp [hn_pos.ne']
    exact one_sub_cos_ge_sq hkt0 hktpi
  have hsum : ∑ k ∈ Finset.Icc 1 n, (2 / Real.pi ^ 2 * ((k : ℝ) ^ 2 * θ) ^ 2) =
      2 / Real.pi ^ 2 * θ ^ 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 4 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _; ring
  have h4 := sum_pow_four_ge n
  have hbound : 2 / (5 * Real.pi ^ 2) * ((n : ℝ) ^ 5 * θ ^ 2) ≤ S n θ := by
    have hstep : 2 / Real.pi ^ 2 * θ ^ 2 * ((n : ℝ) ^ 5 / 5) ≤
        2 / Real.pi ^ 2 * θ ^ 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 4 := by
      gcongr
    have heq : 2 / Real.pi ^ 2 * θ ^ 2 * ((n : ℝ) ^ 5 / 5) =
        2 / (5 * Real.pi ^ 2) * ((n : ℝ) ^ 5 * θ ^ 2) := by ring
    linarith
  have hpow : Real.sqrt n ≤ (n : ℝ) ^ 5 * θ ^ 2 := by
    have hθsq : (δ n) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hδ_pos hθ1 2
    have h1 : (n : ℝ) ^ 5 * (δ n) ^ 2 = (n : ℝ) ^ ((3 : ℝ) / 5) := by
      unfold δ
      rw [← Real.rpow_natCast (n : ℝ) 5, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1; norm_num
    have h2 : Real.sqrt n = (n : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h3 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    calc Real.sqrt n = (n : ℝ) ^ ((1 : ℝ) / 2) := h2
      _ ≤ (n : ℝ) ^ ((3 : ℝ) / 5) := h3
      _ = (n : ℝ) ^ 5 * (δ n) ^ 2 := h1.symm
      _ ≤ (n : ℝ) ^ 5 * θ ^ 2 := by gcongr
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hconst : (1 : ℝ) / 80 ≤ 2 / (5 * Real.pi ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_pos]
  calc Real.sqrt n / 80 = (1 / 80) * Real.sqrt n := by ring
    _ ≤ 2 / (5 * Real.pi ^ 2) * Real.sqrt n := by gcongr
    _ ≤ 2 / (5 * Real.pi ^ 2) * ((n : ℝ) ^ 5 * θ ^ 2) := by gcongr
    _ ≤ S n θ := hbound

private lemma S_ge_on_regionB {n : ℕ} (hn : 100 ≤ n) {θ : ℝ}
    (hθ1 : Real.pi / (n : ℝ) ^ 2 < θ) (hθ2 : θ ≤ Real.pi / (n : ℝ)) :
    Real.sqrt n / 80 ≤ S n θ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hθ_pos : 0 < θ := lt_trans (by positivity) hθ1
  set K : ℕ := Nat.floor (Real.sqrt (Real.pi / θ))
  have hsqrt_lt_n : Real.sqrt (Real.pi / θ) < (n : ℝ) := by
    have h1 : Real.pi / θ < (n : ℝ) ^ 2 := by
      rw [div_lt_iff₀ hθ_pos]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mp hθ1
      linarith
    calc Real.sqrt (Real.pi / θ) < Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) h1
      _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
  have hK_le_n : K ≤ n := by
    have h1 : (K : ℝ) ≤ Real.sqrt (Real.pi / θ) := Nat.floor_le (Real.sqrt_nonneg _)
    have h2 : (K : ℝ) < (n : ℝ) := lt_of_le_of_lt h1 hsqrt_lt_n
    exact_mod_cast h2.le
  have hsqrt_ge : Real.sqrt n ≤ Real.sqrt (Real.pi / θ) := by
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hθ_pos]
    have := (le_div_iff₀ hn_pos).mp hθ2
    linarith
  have hsqrtn_ge : (10 : ℝ) ≤ Real.sqrt n := by
    have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc (10 : ℝ) = Real.sqrt (10 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  have hK_ge : Real.sqrt (Real.pi / θ) / 2 ≤ (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt (Real.pi / θ))
    linarith
  have hS_sub : ∑ k ∈ Finset.Icc 1 K, (1 - Real.cos ((k : ℝ) ^ 2 * θ)) ≤ S n θ := by
    unfold S
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · exact Finset.Icc_subset_Icc_right hK_le_n
    · intro k _ _
      linarith [Real.cos_le_one ((k : ℝ) ^ 2 * θ)]
  have hS_K : 2 / Real.pi ^ 2 * θ ^ 2 * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ 4 ≤
      ∑ k ∈ Finset.Icc 1 K, (1 - Real.cos ((k : ℝ) ^ 2 * θ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.2
    have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (Real.pi / θ) := Nat.floor_le (Real.sqrt_nonneg _)
    have hkt0 : 0 ≤ (k : ℝ) ^ 2 * θ := by positivity
    have hktpi : (k : ℝ) ^ 2 * θ ≤ Real.pi := by
      calc (k : ℝ) ^ 2 * θ ≤ (Real.sqrt (Real.pi / θ)) ^ 2 * θ := by
            gcongr; exact le_trans hk_le hK_le_sqrt
        _ = (Real.pi / θ) * θ := by rw [Real.sq_sqrt (by positivity)]
        _ = Real.pi := div_mul_cancel₀ Real.pi hθ_pos.ne'
    have heq : 2 / Real.pi ^ 2 * θ ^ 2 * (k : ℝ) ^ 4 =
        2 / Real.pi ^ 2 * ((k : ℝ) ^ 2 * θ) ^ 2 := by ring
    rw [heq]
    exact one_sub_cos_ge_sq hkt0 hktpi
  have hK4 := sum_pow_four_ge K
  have hK5 : (Real.sqrt (Real.pi / θ) / 2) ^ 5 ≤ (K : ℝ) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hK_ge 5
  have hpow_simp : (Real.sqrt (Real.pi / θ) / 2) ^ 5 * θ ^ 2 =
      Real.pi ^ 2 * Real.sqrt (Real.pi / θ) / 32 := by
    have hsq : (Real.sqrt (Real.pi / θ)) ^ 2 = Real.pi / θ := Real.sq_sqrt (by positivity)
    have h5 : (Real.sqrt (Real.pi / θ)) ^ 5 = (Real.pi / θ) ^ 2 * Real.sqrt (Real.pi / θ) := by
      calc (Real.sqrt (Real.pi / θ)) ^ 5
          = ((Real.sqrt (Real.pi / θ)) ^ 2) ^ 2 * Real.sqrt (Real.pi / θ) := by ring
        _ = (Real.pi / θ) ^ 2 * Real.sqrt (Real.pi / θ) := by rw [hsq]
    have hne : θ ≠ 0 := hθ_pos.ne'
    rw [div_pow, h5]
    field_simp [hne]
    norm_num
  have hchain : 2 / Real.pi ^ 2 * θ ^ 2 * ((K : ℝ) ^ 5 / 5) ≥
      Real.sqrt n / 80 := by
    have h1 : 2 / Real.pi ^ 2 * θ ^ 2 * ((Real.sqrt (Real.pi / θ) / 2) ^ 5 / 5) ≤
        2 / Real.pi ^ 2 * θ ^ 2 * ((K : ℝ) ^ 5 / 5) := by gcongr
    have h2 : 2 / Real.pi ^ 2 * θ ^ 2 * ((Real.sqrt (Real.pi / θ) / 2) ^ 5 / 5) =
        Real.sqrt (Real.pi / θ) / 80 := by
      have hmul : 2 / Real.pi ^ 2 * θ ^ 2 * ((Real.sqrt (Real.pi / θ) / 2) ^ 5 / 5) =
          2 / (5 * Real.pi ^ 2) * ((Real.sqrt (Real.pi / θ) / 2) ^ 5 * θ ^ 2) := by ring
      rw [hmul, hpow_simp]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi_ne]
      ring
    linarith
  have hmid : 2 / Real.pi ^ 2 * θ ^ 2 * ((K : ℝ) ^ 5 / 5) ≤
      2 / Real.pi ^ 2 * θ ^ 2 * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ 4 := by gcongr
  linarith

private lemma sum_cos_odd_mul_sin (m : ℕ) (θ : ℝ) :
    2 * Real.sin θ * ∑ k ∈ Finset.Icc 1 m, Real.cos ((2 * (k : ℝ) + 1) * θ) =
      Real.sin (2 * ((m : ℝ) + 1) * θ) - Real.sin (2 * θ) := by
  induction m with
  | zero =>
    simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem, mul_add, ih]
    have htrig : 2 * Real.sin θ * Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) =
        Real.sin (2 * (((k + 1 : ℕ) : ℝ) + 1) * θ) -
          Real.sin (2 * ((k : ℝ) + 1) * θ) := by
      have h1 : 2 * (((k + 1 : ℕ) : ℝ) + 1) * θ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ + θ := by
        push_cast; ring
      have h2 : 2 * ((k : ℝ) + 1) * θ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ - θ := by
        push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    linarith

private lemma S_ge_on_regionC {n : ℕ} (hn : 100 ≤ n) {θ : ℝ}
    (hθ1 : Real.pi / (n : ℝ) < θ) (hθ2 : θ ≤ Real.pi - Real.pi / (n : ℝ)) :
    Real.sqrt n / 80 ≤ S n θ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have htri : ∑ k ∈ Finset.Icc 1 (n - 1), (1 - Real.cos ((2 * (k : ℝ) + 1) * θ)) ≤
      4 * S n θ := by
    have h1 : ∑ k ∈ Finset.Icc 1 (n - 1), (1 - Real.cos ((2 * (k : ℝ) + 1) * θ)) ≤
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (2 * ((1 - Real.cos (((k + 1 : ℕ) : ℝ) ^ 2 * θ)) +
            (1 - Real.cos ((k : ℝ) ^ 2 * θ)))) := by
      refine Finset.sum_le_sum ?_
      intro k _
      have heq : (2 * (k : ℝ) + 1) * θ =
          ((k + 1 : ℕ) : ℝ) ^ 2 * θ - (k : ℝ) ^ 2 * θ := by push_cast; ring
      rw [heq]
      exact one_sub_cos_sub_le _ _
    have h2 : ∑ k ∈ Finset.Icc 1 (n - 1),
          (2 * ((1 - Real.cos (((k + 1 : ℕ) : ℝ) ^ 2 * θ)) +
            (1 - Real.cos ((k : ℝ) ^ 2 * θ)))) =
        2 * (∑ k ∈ Finset.Icc 1 (n - 1), (1 - Real.cos (((k + 1 : ℕ) : ℝ) ^ 2 * θ)) +
          ∑ k ∈ Finset.Icc 1 (n - 1), (1 - Real.cos ((k : ℝ) ^ 2 * θ))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hsub1 : ∑ k ∈ Finset.Icc 1 (n - 1), (1 - Real.cos ((k : ℝ) ^ 2 * θ)) ≤ S n θ := by
      unfold S
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le n 1)) ?_
      intro k _ _; linarith [Real.cos_le_one ((k : ℝ) ^ 2 * θ)]
    have hsub2 : ∑ k ∈ Finset.Icc 1 (n - 1), (1 - Real.cos (((k + 1 : ℕ) : ℝ) ^ 2 * θ)) ≤
        S n θ := by
      unfold S
      have himg : ∑ k ∈ Finset.Icc 1 (n - 1), (1 - Real.cos (((k + 1 : ℕ) : ℝ) ^ 2 * θ)) =
          ∑ j ∈ Finset.Icc 2 n, (1 - Real.cos ((j : ℝ) ^ 2 * θ)) := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ _ k₂ _ h; omega
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          refine ⟨j - 1, ?_, by omega⟩
          simp only [Finset.mem_Icc]; omega
        · intro k _; rfl
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num : 1 ≤ 2)) ?_
      intro k _ _; linarith [Real.cos_le_one ((k : ℝ) ^ 2 * θ)]
    linarith
  have hsin_ge : 2 / (n : ℝ) ≤ Real.sin θ := by
    by_cases hhalf : θ ≤ Real.pi / 2
    · have h1 : 2 / Real.pi * θ ≤ Real.sin θ :=
        Real.mul_le_sin (le_trans (by positivity) hθ1.le) hhalf
      have h2 : 2 / (n : ℝ) ≤ 2 / Real.pi * θ := by
        calc 2 / (n : ℝ) = 2 / Real.pi * (Real.pi / (n : ℝ)) := by
              field_simp [Real.pi_ne_zero]
          _ ≤ 2 / Real.pi * θ := by gcongr
      linarith
    · push Not at hhalf
      have h1 : 2 / Real.pi * (Real.pi - θ) ≤ Real.sin (Real.pi - θ) :=
        Real.mul_le_sin (by linarith [Real.pi_pos, div_pos Real.pi_pos hn_pos]) (by linarith)
      rw [Real.sin_pi_sub] at h1
      have h2 : 2 / (n : ℝ) ≤ 2 / Real.pi * (Real.pi - θ) := by
        calc 2 / (n : ℝ) = 2 / Real.pi * (Real.pi / (n : ℝ)) := by
              field_simp [Real.pi_ne_zero]
          _ ≤ 2 / Real.pi * (Real.pi - θ) := by gcongr; linarith
      linarith
  have hsin_pos : 0 < 2 * Real.sin θ := by linarith [show (0 : ℝ) < 2 / (n : ℝ) by positivity]
  have hcos_sum : ∑ k ∈ Finset.Icc 1 (n - 1), Real.cos ((2 * (k : ℝ) + 1) * θ) ≤ (n : ℝ) / 2 := by
    have hid := sum_cos_odd_mul_sin (n - 1) θ
    have hnum : Real.sin (2 * (((n - 1 : ℕ) : ℝ) + 1) * θ) - Real.sin (2 * θ) ≤ 2 := by
      linarith [Real.sin_le_one (2 * (((n - 1 : ℕ) : ℝ) + 1) * θ),
        Real.neg_one_le_sin (2 * θ)]
    have h1 : 2 * Real.sin θ * ∑ k ∈ Finset.Icc 1 (n - 1), Real.cos ((2 * (k : ℝ) + 1) * θ) ≤ 2 := by
      linarith
    have h2 : ∑ k ∈ Finset.Icc 1 (n - 1), Real.cos ((2 * (k : ℝ) + 1) * θ) ≤
        2 / (2 * Real.sin θ) := (le_div_iff₀' hsin_pos).mpr h1
    have h3 : 2 / (2 * Real.sin θ) ≤ (n : ℝ) / 2 := by
      rw [div_le_div_iff₀ hsin_pos (by norm_num)]
      have : 4 ≤ (n : ℝ) * (2 * Real.sin θ) := by
        calc (4 : ℝ) = (n : ℝ) * (2 * (2 / (n : ℝ))) := by field_simp [hn_pos.ne']; ring
          _ ≤ (n : ℝ) * (2 * Real.sin θ) := by gcongr
      linarith
    linarith
  have hcard : ∑ _k ∈ Finset.Icc 1 (n - 1), (1 : ℝ) = (n : ℝ) - 1 := by
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have hsub : n - 1 + 1 - 1 = n - 1 := by omega
    rw [hsub]
    have h1 : (1 : ℕ) ≤ n := by omega
    rw [Nat.cast_sub h1]; norm_num
  have hdiff : ∑ k ∈ Finset.Icc 1 (n - 1), (1 - Real.cos ((2 * (k : ℝ) + 1) * θ)) =
      ((n : ℝ) - 1) - ∑ k ∈ Finset.Icc 1 (n - 1), Real.cos ((2 * (k : ℝ) + 1) * θ) := by
    rw [Finset.sum_sub_distrib, hcard]
  have hS_ge : ((n : ℝ) / 2 - 1) / 4 ≤ S n θ := by linarith
  have hsqrt_le : Real.sqrt n ≤ (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma one_sub_cos_odd_sq_ge_one {j : ℕ} {θ : ℝ}
    (h1 : 0 ≤ ((2 * j + 1 : ℕ) : ℝ) ^ 2 * (Real.pi - θ))
    (h2 : ((2 * j + 1 : ℕ) : ℝ) ^ 2 * (Real.pi - θ) ≤ Real.pi / 2) :
    1 ≤ 1 - Real.cos (((2 * j + 1 : ℕ) : ℝ) ^ 2 * θ) := by
  set φ := Real.pi - θ
  have hodd : ∃ m : ℕ, (2 * j + 1) ^ 2 = 2 * m + 1 := ⟨2 * j ^ 2 + 2 * j, by ring⟩
  obtain ⟨m, hm⟩ := hodd
  have harg : ((2 * j + 1 : ℕ) : ℝ) ^ 2 * θ =
      ((2 * m + 1 : ℕ) : ℝ) * Real.pi - ((2 * j + 1 : ℕ) : ℝ) ^ 2 * φ := by
    have hcast : ((2 * j + 1 : ℕ) : ℝ) ^ 2 = ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hm
    rw [← hcast]
    simp only [φ]; ring
  have hcos_eq : Real.cos (((2 * j + 1 : ℕ) : ℝ) ^ 2 * θ) =
      -Real.cos (((2 * j + 1 : ℕ) : ℝ) ^ 2 * φ) := by
    rw [harg]
    have hshift : ((2 * m + 1 : ℕ) : ℝ) * Real.pi - ((2 * j + 1 : ℕ) : ℝ) ^ 2 * φ =
        (Real.pi - ((2 * j + 1 : ℕ) : ℝ) ^ 2 * φ) + (m : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hshift, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
  rw [hcos_eq]
  have hcos_nonneg : 0 ≤ Real.cos (((2 * j + 1 : ℕ) : ℝ) ^ 2 * φ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2⟩
  linarith

private lemma S_ge_count_odd {n M : ℕ} {θ : ℝ} (hM : M ≤ n)
    (hbound : ∀ j < M / 2, ((2 * j + 1 : ℕ) : ℝ) ^ 2 * (Real.pi - θ) ≤ Real.pi / 2)
    (hθ : θ ≤ Real.pi) :
    ((M / 2 : ℕ) : ℝ) ≤ S n θ := by
  unfold S
  have hinj : ∀ j ∈ Finset.range (M / 2), 2 * j + 1 ∈ Finset.Icc 1 n := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  have hsub : Finset.image (fun j : ℕ => 2 * j + 1) (Finset.range (M / 2)) ⊆ Finset.Icc 1 n := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    exact hinj j hj
  have hsum1 : ∑ k ∈ Finset.image (fun j : ℕ => 2 * j + 1) (Finset.range (M / 2)),
      (1 - Real.cos ((k : ℝ) ^ 2 * θ)) ≤
      ∑ k ∈ Finset.Icc 1 n, (1 - Real.cos ((k : ℝ) ^ 2 * θ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro k _ _; linarith [Real.cos_le_one ((k : ℝ) ^ 2 * θ)]
  rw [Finset.sum_image (fun a _ b _ h => by omega)] at hsum1
  have hsum2 : ∑ _j ∈ Finset.range (M / 2), (1 : ℝ) ≤
      ∑ j ∈ Finset.range (M / 2), (1 - Real.cos (((2 * j + 1 : ℕ) : ℝ) ^ 2 * θ)) := by
    refine Finset.sum_le_sum ?_
    intro j hj
    rw [Finset.mem_range] at hj
    exact one_sub_cos_odd_sq_ge_one (by positivity) (hbound j hj)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum2
  linarith

private lemma S_ge_on_regionD {n : ℕ} (hn : 100 ≤ n) {θ : ℝ}
    (hθ1 : Real.pi - Real.pi / (n : ℝ) < θ) (hθ2 : θ ≤ Real.pi) :
    Real.sqrt n / 80 ≤ S n θ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set φ := Real.pi - θ
  have hφ0 : 0 ≤ φ := by linarith
  have hφ_lt : φ < Real.pi / (n : ℝ) := by linarith
  by_cases hsmall : φ ≤ Real.pi / (2 * (n : ℝ) ^ 2)
  · have hcount := S_ge_count_odd (n := n) (M := n) (θ := θ) le_rfl (by
      intro j hj
      have hk : ((2 * j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * j + 1 ≤ n)
      calc ((2 * j + 1 : ℕ) : ℝ) ^ 2 * φ ≤ (n : ℝ) ^ 2 * (Real.pi / (2 * (n : ℝ) ^ 2)) := by
            gcongr
        _ = Real.pi / 2 := by field_simp [hn_pos.ne']) hθ2
    have hdiv : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : (n : ℕ) ≤ 2 * (n / 2) + 1 := by omega
      have hcast : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) := by
      calc Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
    linarith
  · push Not at hsmall
    have hφ_pos : 0 < φ := lt_trans (by positivity) hsmall
    set K : ℕ := Nat.floor (Real.sqrt (Real.pi / (2 * φ)))
    have hK_le_n : K ≤ n := by
      have h1 : Real.pi / (2 * φ) < (n : ℝ) ^ 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 2)).mp hsmall
        linarith
      have h2 : Real.sqrt (Real.pi / (2 * φ)) < (n : ℝ) := by
        calc Real.sqrt (Real.pi / (2 * φ)) < Real.sqrt ((n : ℝ) ^ 2) :=
              Real.sqrt_lt_sqrt (by positivity) h1
          _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
      have h3 : (K : ℝ) < (n : ℝ) := lt_of_le_of_lt (Nat.floor_le (Real.sqrt_nonneg _)) h2
      exact_mod_cast h3.le
    have hcount := S_ge_count_odd (n := n) (M := K) (θ := θ) hK_le_n (by
      intro j hj
      have hk : ((2 * j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 2 * j + 1 ≤ K)
      have hK_le : (K : ℝ) ≤ Real.sqrt (Real.pi / (2 * φ)) := Nat.floor_le (Real.sqrt_nonneg _)
      calc ((2 * j + 1 : ℕ) : ℝ) ^ 2 * φ
          ≤ (Real.sqrt (Real.pi / (2 * φ))) ^ 2 * φ := by
            gcongr; exact le_trans hk hK_le
        _ = (Real.pi / (2 * φ)) * φ := by rw [Real.sq_sqrt (by positivity)]
        _ = Real.pi / 2 := by field_simp [hφ_pos.ne']) hθ2
    have hK_ge : Real.sqrt ((n : ℝ) / 2) - 1 ≤ (K : ℝ) := by
      have h1 : (n : ℝ) / 2 ≤ Real.pi / (2 * φ) := by
        rw [le_div_iff₀ (by positivity)]
        have := (lt_div_iff₀ hn_pos).mp hφ_lt
        linarith
      have h2 : Real.sqrt ((n : ℝ) / 2) ≤ Real.sqrt (Real.pi / (2 * φ)) := Real.sqrt_le_sqrt h1
      have h3 := Nat.lt_floor_add_one (Real.sqrt (Real.pi / (2 * φ)))
      linarith
    have hdiv : ((K : ℝ) - 1) / 2 ≤ ((K / 2 : ℕ) : ℝ) := by
      have : K ≤ 2 * (K / 2) + 1 := by omega
      have hcast : (K : ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hsqrt_half : (1 / 2) * Real.sqrt n ≤ Real.sqrt ((n : ℝ) / 2) := by
      rw [Real.sqrt_div hn_pos.le]
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := Real.sqrt_sq (by norm_num)
      have hinv : (1 : ℝ) / 2 ≤ (Real.sqrt 2)⁻¹ := by
        rw [one_div, inv_le_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
        exact hsq2
      calc (1 / 2) * Real.sqrt n ≤ (Real.sqrt 2)⁻¹ * Real.sqrt n := by gcongr
        _ = Real.sqrt n / Real.sqrt 2 := by rw [div_eq_mul_inv, mul_comm]
    have hsqrtn_ge : (10 : ℝ) ≤ Real.sqrt n := by
      have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc (10 : ℝ) = Real.sqrt (10 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
    linarith

lemma S_ge_on_tail {n : ℕ} (hn : 100 ≤ n) {θ : ℝ} (hθ1 : δ n ≤ θ) (hθ2 : θ ≤ Real.pi) :
    Real.sqrt n / 80 ≤ S n θ := by
  by_cases hA : θ ≤ Real.pi / (n : ℝ) ^ 2
  · exact S_ge_on_regionA hn hθ1 hA
  · push Not at hA
    by_cases hB : θ ≤ Real.pi / (n : ℝ)
    · exact S_ge_on_regionB hn hA hB
    · push Not at hB
      by_cases hC : θ ≤ Real.pi - Real.pi / (n : ℝ)
      · exact S_ge_on_regionC hn hB hC
      · push Not at hC
        exact S_ge_on_regionD hn hC hθ2

lemma tail_integral_tendsto_zero :
    Tendsto (fun n : ℕ =>
        (n : ℝ) ^ ((5 : ℝ) / 2) * ((1 / Real.pi) * ∫ θ in (δ n)..Real.pi, F n θ))
      atTop (𝓝 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖(n : ℝ) ^ ((5 : ℝ) / 2) * ((1 / Real.pi) * ∫ θ in (δ n)..Real.pi, F n θ)‖ ≤
        (n : ℝ) ^ ((5 : ℝ) / 2) * Real.exp (-Real.sqrt n / 360) := by
    filter_upwards [eventually_ge_atTop 100] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hδ_pos : 0 ≤ δ n := Real.rpow_nonneg hn_pos.le _
    have hδ_le_one : δ n ≤ 1 := by
      unfold δ
      calc (n : ℝ) ^ (-(11 : ℝ) / 5) ≤ (n : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = 1 := Real.rpow_zero _
    have hδ_le_pi : δ n ≤ Real.pi := le_trans hδ_le_one (by linarith [Real.pi_gt_three])
    have hint_bound : ‖∫ θ in (δ n)..Real.pi, F n θ‖ ≤
        Real.exp (-Real.sqrt n / 360) * |Real.pi - δ n| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro θ hθ
      rw [Set.uIoc_of_le hδ_le_pi] at hθ
      rw [Real.norm_eq_abs]
      calc |F n θ| ≤ Real.exp (-(2 / 9) * S n θ) := abs_F_le_exp_neg_S n θ
        _ ≤ Real.exp (-(2 / 9) * (Real.sqrt n / 80)) := by
            apply Real.exp_le_exp.mpr
            linarith [S_ge_on_tail hn hθ.1.le hθ.2]
        _ = Real.exp (-Real.sqrt n / 360) := by congr 1; ring
    rw [abs_of_nonneg (by linarith)] at hint_bound
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.pi)]
    have hpi_factor : (1 / Real.pi) * (Real.exp (-Real.sqrt n / 360) * (Real.pi - δ n)) ≤
        Real.exp (-Real.sqrt n / 360) := by
      have h1 : (Real.pi - δ n) / Real.pi ≤ 1 := by
        rw [div_le_one Real.pi_pos]; linarith
      calc (1 / Real.pi) * (Real.exp (-Real.sqrt n / 360) * (Real.pi - δ n))
          = Real.exp (-Real.sqrt n / 360) * ((Real.pi - δ n) / Real.pi) := by ring
        _ ≤ Real.exp (-Real.sqrt n / 360) * 1 := by gcongr
        _ = Real.exp (-Real.sqrt n / 360) := mul_one _
    have h2 : (1 / Real.pi) * ‖∫ θ in (δ n)..Real.pi, F n θ‖ ≤
        Real.exp (-Real.sqrt n / 360) := by
      calc (1 / Real.pi) * ‖∫ θ in (δ n)..Real.pi, F n θ‖
          ≤ (1 / Real.pi) * (Real.exp (-Real.sqrt n / 360) * (Real.pi - δ n)) := by gcongr
        _ ≤ Real.exp (-Real.sqrt n / 360) := hpi_factor
    gcongr
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 2) * Real.exp (-Real.sqrt n / 360))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (360 : ℝ) ^ 5 * (x ^ 5 * Real.exp (-x))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).const_mul ((360 : ℝ) ^ 5)
    have h2 : Tendsto (fun n : ℕ => Real.sqrt n / 360) atTop atTop :=
      (tendsto_atTop_atTop_of_monotone (fun a b hab => Real.sqrt_le_sqrt (Nat.cast_le.mpr hab))
        (fun b => ⟨Nat.ceil (max b 0 ^ 2), by
          have h := Nat.le_ceil (max b 0 ^ 2)
          calc b ≤ max b 0 := le_max_left _ _
            _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
            _ ≤ Real.sqrt (Nat.ceil (max b 0 ^ 2) : ℕ) := Real.sqrt_le_sqrt h⟩)).atTop_div_const
        (by norm_num)
    have h3 := h1.comp h2
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpow : (n : ℝ) ^ ((5 : ℝ) / 2) = (Real.sqrt n) ^ 5 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      congr 1; norm_num
    simp only [Function.comp_apply, hpow]
    ring_nf
  exact squeeze_zero_norm' hbound hlim

/-! ### Section 5: Taylor bounds and Gaussian peak on `[0, δ n]` -/

private lemma one_sub_sq_div_two_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 ≤ Real.cos t := by
  have hmono : MonotoneOn (fun x => Real.cos x - (1 - x ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_cos.sub (by fun_prop)).continuousOn
    · exact (Real.differentiable_cos.sub (by fun_prop)).differentiableOn
    · intro x hx
      rw [interior_Ici] at hx
      have h1 := Real.hasDerivAt_cos x
      have h2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (0 - (2 * x ^ 1) / 2) x :=
        (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)
      have hd : HasDerivAt (fun y : ℝ => Real.cos y - (1 - y ^ 2 / 2))
          (-Real.sin x - (0 - (2 * x ^ 1) / 2)) x := h1.sub h2
      rw [hd.deriv]
      linarith [Real.sin_le hx.le]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, sub_self] at h0
  linarith

private lemma cos_le_one_sub_sq_add_fourth {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have hsin_ge : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 6 ≤ Real.sin x := by
    intro x hx
    have hmono : MonotoneOn (fun y => Real.sin y - (y - y ^ 3 / 6)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_sin.sub (by fun_prop)).continuousOn
      · exact (Real.differentiable_sin.sub (by fun_prop)).differentiableOn
      · intro y hy
        rw [interior_Ici] at hy
        have h1 := Real.hasDerivAt_sin y
        have h2 : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6) (1 - (3 * y ^ 2) / 6) y :=
          (hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)
        have hd : HasDerivAt (fun z : ℝ => Real.sin z - (z - z ^ 3 / 6))
            (Real.cos y - (1 - (3 * y ^ 2) / 6)) y := h1.sub h2
        rw [hd.deriv]
        linarith [one_sub_sq_div_two_le_cos hy.le]
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_self] at h0
    linarith
  have hmono : MonotoneOn (fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((by fun_prop : Continuous fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24).sub
        Real.continuous_cos).continuousOn
    · exact ((by fun_prop : Differentiable ℝ fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24).sub
        Real.differentiable_cos).differentiableOn
    · intro y hy
      rw [interior_Ici] at hy
      have h1 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24)
          (0 - (2 * y ^ 1) / 2 + (4 * y ^ 3) / 24) y :=
        ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
          ((hasDerivAt_pow 4 y).div_const 24)
      have hd : HasDerivAt (fun z : ℝ => (1 - z ^ 2 / 2 + z ^ 4 / 24) - Real.cos z)
          ((0 - (2 * y ^ 1) / 2 + (4 * y ^ 3) / 24) - (-Real.sin y)) y :=
        h1.sub (Real.hasDerivAt_cos y)
      rw [hd.deriv]
      linarith [hsin_ge y hy.le]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, add_zero, sub_self] at h0
  linarith

private lemma exp_neg_le_one_sub_add_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have hmono : MonotoneOn (fun y => 1 - y + y ^ 2 / 2 - Real.exp (-y)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((by fun_prop : Continuous fun y : ℝ => 1 - y + y ^ 2 / 2).sub
        (Real.continuous_exp.comp continuous_neg)).continuousOn
    · exact ((by fun_prop : Differentiable ℝ fun y : ℝ => 1 - y + y ^ 2 / 2).sub
        (Real.differentiable_exp.comp differentiable_neg)).differentiableOn
    · intro y hy
      rw [interior_Ici] at hy
      have h1 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2) (0 - 1 + (2 * y ^ 1) / 2) y :=
        ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2)
      have h2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (Real.exp (-y) * (-1)) y :=
        (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
      have hd : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - Real.exp (-z))
          ((0 - 1 + (2 * y ^ 1) / 2) - (Real.exp (-y) * (-1))) y := h1.sub h2
      rw [hd.deriv]
      linarith [Real.add_one_le_exp (-y)]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [neg_zero, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero, add_zero, sub_self] at h0
  linarith

private lemma factor_sandwich {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ ε) :
    Real.exp (-(1 + ε) * t ^ 2 / 3) ≤ (1 + 2 * Real.cos t) / 3 ∧
      (1 + 2 * Real.cos t) / 3 ≤ Real.exp (-(1 - ε) * t ^ 2 / 3) := by
  have hcos_lo := one_sub_sq_div_two_le_cos ht0
  have hcos_hi := cos_le_one_sub_sq_add_fourth ht0
  constructor
  · have hx : 0 ≤ (1 + ε) * t ^ 2 / 3 := by positivity
    have hexp := exp_neg_le_one_sub_add_sq hx
    have hneg : -((1 + ε) * t ^ 2 / 3) = -(1 + ε) * t ^ 2 / 3 := by ring
    rw [hneg] at hexp
    have hquad : ((1 + ε) * t ^ 2 / 3) ^ 2 / 2 ≤ ε * t ^ 2 / 3 := by
      have h1 : (1 + ε) ^ 2 ≤ 6 := by nlinarith
      have h2 : (1 + ε) ^ 2 * t ^ 2 ≤ 6 * ε := by nlinarith [sq_nonneg t]
      nlinarith [sq_nonneg t]
    linarith
  · have h1 : (1 + 2 * Real.cos t) / 3 ≤ 1 - t ^ 2 / 3 + t ^ 4 / 36 := by linarith
    have h2 : t ^ 4 / 36 ≤ ε * t ^ 2 / 3 := by nlinarith [sq_nonneg t]
    have h3 : 1 - (1 - ε) * t ^ 2 / 3 ≤ Real.exp (-(1 - ε) * t ^ 2 / 3) := by
      have := Real.add_one_le_exp (-(1 - ε) * t ^ 2 / 3)
      linarith
    linarith

private lemma gaussian_peak_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ =>
        (n : ℝ) ^ ((5 : ℝ) / 2) *
          ((1 / Real.pi) *
            ∫ θ in (0 : ℝ)..(δ n), Real.exp (-c * (n : ℝ) ^ 5 / 15 * θ ^ 2)))
      atTop (𝓝 (Real.sqrt (15 / c) / (2 * Real.sqrt Real.pi))) := by
  have hsub : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((5 : ℝ) / 2) *
        ((1 / Real.pi) *
          ∫ θ in (0 : ℝ)..(δ n), Real.exp (-c * (n : ℝ) ^ 5 / 15 * θ ^ 2)) =
        (Real.sqrt (15 / c) / Real.pi) *
          ∫ u in (0 : ℝ)..(Real.sqrt (c / 15) * (n : ℝ) ^ ((3 : ℝ) / 10)),
            Real.exp (-u ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    set A : ℝ := Real.sqrt (c * (n : ℝ) ^ 5 / 15)
    have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
    have hA_eq : A = Real.sqrt (c / 15) * (n : ℝ) ^ ((5 : ℝ) / 2) := by
      simp only [A]
      rw [show c * (n : ℝ) ^ 5 / 15 = (c / 15) * (n : ℝ) ^ 5 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ 5),
        ← Real.rpow_natCast (n : ℝ) 5, ← Real.rpow_mul hn_pos.le]
      congr 2; norm_num
    have hfun : (fun θ : ℝ => Real.exp (-c * (n : ℝ) ^ 5 / 15 * θ ^ 2)) =
        (fun θ : ℝ => Real.exp (-(A * θ) ^ 2)) := by
      ext θ
      congr 1
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hfun]
    have hcomp := intervalIntegral.integral_comp_mul_left (f := fun u : ℝ => Real.exp (-u ^ 2))
      (a := 0) (b := δ n) hA_pos.ne'
    simp only [mul_zero] at hcomp
    rw [hcomp]
    have hupper : A * δ n = Real.sqrt (c / 15) * (n : ℝ) ^ ((3 : ℝ) / 10) := by
      unfold δ
      rw [hA_eq, mul_assoc, ← Real.rpow_add hn_pos]
      congr 2; norm_num
    rw [hupper]
    have hcoeff : (n : ℝ) ^ ((5 : ℝ) / 2) * (1 / Real.pi * A⁻¹) =
        Real.sqrt (15 / c) / Real.pi := by
      rw [hA_eq, mul_inv]
      have hpow_ne : (n : ℝ) ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      have hinv_sqrt : (Real.sqrt (c / 15))⁻¹ = Real.sqrt (15 / c) := by
        rw [← Real.sqrt_inv, inv_div]
      rw [hinv_sqrt]
      field_simp [hpow_ne, Real.pi_ne_zero]
    rw [smul_eq_mul]
    calc (n : ℝ) ^ ((5 : ℝ) / 2) * (1 / Real.pi * (A⁻¹ *
            ∫ u in (0 : ℝ)..(Real.sqrt (c / 15) * (n : ℝ) ^ ((3 : ℝ) / 10)),
              Real.exp (-u ^ 2)))
        = ((n : ℝ) ^ ((5 : ℝ) / 2) * (1 / Real.pi * A⁻¹)) *
            ∫ u in (0 : ℝ)..(Real.sqrt (c / 15) * (n : ℝ) ^ ((3 : ℝ) / 10)),
              Real.exp (-u ^ 2) := by ring
      _ = (Real.sqrt (15 / c) / Real.pi) *
            ∫ u in (0 : ℝ)..(Real.sqrt (c / 15) * (n : ℝ) ^ ((3 : ℝ) / 10)),
              Real.exp (-u ^ 2) := by rw [hcoeff]
  have hint_tendsto : Tendsto (fun n : ℕ =>
      ∫ u in (0 : ℝ)..(Real.sqrt (c / 15) * (n : ℝ) ^ ((3 : ℝ) / 10)), Real.exp (-u ^ 2))
      atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
    have hgauss : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2) = Real.sqrt Real.pi / 2 := by
      have h := integral_gaussian_Ioi (1 : ℝ)
      simpa using h
    rw [← hgauss]
    have hint : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2)) (Set.Ioi 0) volume := by
      have := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      exact (by simpa using this : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) volume).integrableOn
    have htop : Tendsto (fun n : ℕ => Real.sqrt (c / 15) * (n : ℝ) ^ ((3 : ℝ) / 10))
        atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 10)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (Real.sqrt_pos.mpr (by positivity))
    exact intervalIntegral_tendsto_integral_Ioi 0 hint htop
  have hlim : Tendsto (fun n : ℕ =>
      (Real.sqrt (15 / c) / Real.pi) *
        ∫ u in (0 : ℝ)..(Real.sqrt (c / 15) * (n : ℝ) ^ ((3 : ℝ) / 10)), Real.exp (-u ^ 2))
      atTop (𝓝 (Real.sqrt (15 / c) / (2 * Real.sqrt Real.pi))) := by
    have h := hint_tendsto.const_mul (Real.sqrt (15 / c) / Real.pi)
    convert h using 2
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hne, Real.pi_ne_zero]
    nlinarith [hsq]
  exact hlim.congr' (hsub.mono fun n hn => hn.symm)

lemma main_peak_tendsto :
    Tendsto (fun n : ℕ =>
        (n : ℝ) ^ ((5 : ℝ) / 2) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..(δ n), F n θ))
      atTop (𝓝 (Real.sqrt 15 / (2 * Real.sqrt Real.pi))) := by
  set L : ℝ := Real.sqrt 15 / (2 * Real.sqrt Real.pi)
  rw [Metric.tendsto_atTop]
  intro η hη
  have hcont_lo : ContinuousAt (fun x : ℝ => Real.sqrt (15 / (1 + 3 * x)) / (2 * Real.sqrt Real.pi)) 0 := by
    fun_prop (disch := norm_num)
  have hcont_hi : ContinuousAt (fun x : ℝ => Real.sqrt (15 / (1 - x)) / (2 * Real.sqrt Real.pi)) 0 := by
    fun_prop (disch := norm_num)
  rw [Metric.continuousAt_iff] at hcont_lo hcont_hi
  obtain ⟨d1, hd1, h1⟩ := hcont_lo (η / 2) (half_pos hη)
  obtain ⟨d2, hd2, h2⟩ := hcont_hi (η / 2) (half_pos hη)
  set ε : ℝ := min (min d1 d2) (1 / 4) / 2 with hε_def
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / 4 := by
    have : min (min d1 d2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
    linarith
  have hε_d1 : dist ε 0 < d1 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    have : min (min d1 d2) (1 / 4) ≤ d1 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hε_d2 : dist ε 0 < d2 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    have : min (min d1 d2) (1 / 4) ≤ d2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hL_lo : L - η / 2 < Real.sqrt (15 / (1 + 3 * ε)) / (2 * Real.sqrt Real.pi) := by
    have := h1 hε_d1
    simp only [mul_zero, add_zero, div_one] at this
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).1]
  have hL_hi : Real.sqrt (15 / (1 - ε)) / (2 * Real.sqrt Real.pi) < L + η / 2 := by
    have := h2 hε_d2
    simp only [sub_zero, div_one] at this
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2]
  have hsand : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((5 : ℝ) / 2) *
          ((1 / Real.pi) *
            ∫ θ in (0 : ℝ)..(δ n), Real.exp (-(1 + 3 * ε) * (n : ℝ) ^ 5 / 15 * θ ^ 2)) ≤
        (n : ℝ) ^ ((5 : ℝ) / 2) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..(δ n), F n θ) ∧
      (n : ℝ) ^ ((5 : ℝ) / 2) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..(δ n), F n θ) ≤
        (n : ℝ) ^ ((5 : ℝ) / 2) *
          ((1 / Real.pi) *
            ∫ θ in (0 : ℝ)..(δ n), Real.exp (-(1 - ε) * (n : ℝ) ^ 5 / 15 * θ ^ 2)) := by
    have hpow_zero : Tendsto (fun n : ℕ => (n : ℝ) ^ (-((2 : ℝ) / 5))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (2 : ℝ) / 5)).comp
        tendsto_natCast_atTop_atTop
    have hev1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-((2 : ℝ) / 5)) ≤ ε :=
      hpow_zero.eventually (Iic_mem_nhds hε0)
    have hev2 : ∀ᶠ n : ℕ in atTop, 5 / ε ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (5 / ε))
    filter_upwards [eventually_ge_atTop 1, hev1, hev2] with n hn hpow_le hn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hδ0 : 0 ≤ δ n := Real.rpow_nonneg hn_pos.le _
    have hpoint : ∀ θ ∈ Set.Icc (0 : ℝ) (δ n),
        Real.exp (-(1 + 3 * ε) * (n : ℝ) ^ 5 / 15 * θ ^ 2) ≤ F n θ ∧
          F n θ ≤ Real.exp (-(1 - ε) * (n : ℝ) ^ 5 / 15 * θ ^ 2) := by
      intro θ hθ
      have hθ0 : 0 ≤ θ := hθ.1
      have hθ_le : θ ≤ δ n := hθ.2
      have hterm_sq : ∀ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 2 * θ) ^ 2 ≤ ε := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
        calc ((k : ℝ) ^ 2 * θ) ^ 2 ≤ ((n : ℝ) ^ 2 * δ n) ^ 2 := by gcongr
          _ = (n : ℝ) ^ (-((2 : ℝ) / 5)) := by
              unfold δ
              rw [mul_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_natCast _ 2,
                ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le,
                ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
              congr 1; norm_num
          _ ≤ ε := hpow_le
      have hprod_lo : ∏ k ∈ Finset.Icc 1 n,
            Real.exp (-(1 + ε) * ((k : ℝ) ^ 2 * θ) ^ 2 / 3) ≤ F n θ := by
        unfold F
        refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) ?_
        intro k hk
        exact (factor_sandwich hε0 hε1 (by positivity) (hterm_sq k hk)).1
      have hprod_hi : F n θ ≤ ∏ k ∈ Finset.Icc 1 n,
            Real.exp (-(1 - ε) * ((k : ℝ) ^ 2 * θ) ^ 2 / 3) := by
        unfold F
        refine Finset.prod_le_prod ?_ ?_
        · intro k hk
          exact le_trans (Real.exp_pos _).le
            (factor_sandwich hε0 hε1 (by positivity) (hterm_sq k hk)).1
        · intro k hk
          exact (factor_sandwich hε0 hε1 (by positivity) (hterm_sq k hk)).2
      rw [← Real.exp_sum] at hprod_lo hprod_hi
      have hsum_lo : -(1 + 3 * ε) * (n : ℝ) ^ 5 / 15 * θ ^ 2 ≤
          ∑ k ∈ Finset.Icc 1 n, (-(1 + ε) * ((k : ℝ) ^ 2 * θ) ^ 2 / 3) := by
        have heq : ∑ k ∈ Finset.Icc 1 n, (-(1 + ε) * ((k : ℝ) ^ 2 * θ) ^ 2 / 3) =
            -(1 + ε) * θ ^ 2 / 3 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 4 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro k _; ring
        rw [heq]
        have h4 := sum_pow_four_le n
        have hn4_le : (n : ℝ) ^ 4 ≤ ε * (n : ℝ) ^ 5 / 5 := by
          have h5 : 5 ≤ (n : ℝ) * ε := (div_le_iff₀ hε0).mp hn_ge
          have h4pos : 0 ≤ (n : ℝ) ^ 4 := by positivity
          nlinarith
        have hsum_le : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 4 ≤ (1 + ε) * (n : ℝ) ^ 5 / 5 := by
          linarith
        have hcoeff : (1 + ε) * ((1 + ε) * (n : ℝ) ^ 5 / 5) ≤ (1 + 3 * ε) * (n : ℝ) ^ 5 / 5 := by
          have : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by nlinarith
          have h5pos : 0 ≤ (n : ℝ) ^ 5 / 5 := by positivity
          nlinarith
        have hmul : (1 + ε) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 4 ≤
            (1 + 3 * ε) * (n : ℝ) ^ 5 / 5 := by nlinarith
        nlinarith [sq_nonneg θ]
      have hsum_hi : ∑ k ∈ Finset.Icc 1 n, (-(1 - ε) * ((k : ℝ) ^ 2 * θ) ^ 2 / 3) ≤
          -(1 - ε) * (n : ℝ) ^ 5 / 15 * θ ^ 2 := by
        have heq : ∑ k ∈ Finset.Icc 1 n, (-(1 - ε) * ((k : ℝ) ^ 2 * θ) ^ 2 / 3) =
            -(1 - ε) * θ ^ 2 / 3 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 4 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro k _; ring
        rw [heq]
        have h4 := sum_pow_four_ge n
        have hcpos : 0 ≤ (1 - ε) * θ ^ 2 / 3 := by
          have : 0 ≤ 1 - ε := by linarith
          positivity
        nlinarith
      exact ⟨le_trans (Real.exp_le_exp.mpr hsum_lo) hprod_lo,
        le_trans hprod_hi (Real.exp_le_exp.mpr hsum_hi)⟩
    constructor
    · have hint : ∫ θ in (0 : ℝ)..(δ n), Real.exp (-(1 + 3 * ε) * (n : ℝ) ^ 5 / 15 * θ ^ 2) ≤
          ∫ θ in (0 : ℝ)..(δ n), F n θ := by
        refine intervalIntegral.integral_mono_on hδ0
          (Continuous.intervalIntegrable (by fun_prop) 0 (δ n))
          ((continuous_F n).intervalIntegrable 0 (δ n)) ?_
        intro θ hθ; exact (hpoint θ hθ).1
      gcongr
    · have hint : ∫ θ in (0 : ℝ)..(δ n), F n θ ≤
          ∫ θ in (0 : ℝ)..(δ n), Real.exp (-(1 - ε) * (n : ℝ) ^ 5 / 15 * θ ^ 2) := by
        refine intervalIntegral.integral_mono_on hδ0
          ((continuous_F n).intervalIntegrable 0 (δ n))
          (Continuous.intervalIntegrable (by fun_prop) 0 (δ n)) ?_
        intro θ hθ; exact (hpoint θ hθ).2
      gcongr
  have hlo_lim := gaussian_peak_tendsto (1 + 3 * ε) (by linarith)
  have hhi_lim := gaussian_peak_tendsto (1 - ε) (by linarith)
  have hev_lo : ∀ᶠ n : ℕ in atTop,
      L - η < (n : ℝ) ^ ((5 : ℝ) / 2) *
        ((1 / Real.pi) *
          ∫ θ in (0 : ℝ)..(δ n), Real.exp (-(1 + 3 * ε) * (n : ℝ) ^ 5 / 15 * θ ^ 2)) :=
    hlo_lim.eventually (Ioi_mem_nhds (by linarith))
  have hev_hi : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((5 : ℝ) / 2) *
        ((1 / Real.pi) *
          ∫ θ in (0 : ℝ)..(δ n), Real.exp (-(1 - ε) * (n : ℝ) ^ 5 / 15 * θ ^ 2)) < L + η :=
    hhi_lim.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsand.and (hev_lo.and hev_hi))
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨⟨h1, h2⟩, h3, h4⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Section 6: Assembly of the main asymptotic equivalence -/

lemma normalized_a_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 2) * ((a n : ℝ) / (3 : ℝ) ^ n))
      atTop (𝓝 (Real.sqrt 15 / (2 * Real.sqrt Real.pi))) := by
  have hsplit : ∀ n : ℕ,
      (n : ℝ) ^ ((5 : ℝ) / 2) * ((a n : ℝ) / (3 : ℝ) ^ n) =
        (n : ℝ) ^ ((5 : ℝ) / 2) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..(δ n), F n θ) +
        (n : ℝ) ^ ((5 : ℝ) / 2) * ((1 / Real.pi) * ∫ θ in (δ n)..Real.pi, F n θ) := by
    intro n
    rw [a_div_three_pow_eq_integral]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_F n).intervalIntegrable (μ := volume) 0 (δ n))
      ((continuous_F n).intervalIntegrable (μ := volume) (δ n) Real.pi)
    rw [← hadd]
    ring
  simp_rw [hsplit]
  simpa using main_peak_tendsto.add tail_integral_tendsto_zero

end OMA.S_oeis_a350249_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a350249.main := by
  open OMA.S_oeis_a350249 OMA.S_oeis_a350249_Proof Filter Asymptotics Topology in
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim := normalized_a_tendsto
    have hL_pos : 0 < Real.sqrt 15 / (2 * Real.sqrt Real.pi) := by positivity
    have hdiv := hlim.div_const (Real.sqrt 15 / (2 * Real.sqrt Real.pi))
    rw [div_self hL_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpow3 : (3 : ℝ) ^ ((n : ℝ) + 1 / 2) = (3 : ℝ) ^ n * Real.sqrt 3 := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast, Real.sqrt_eq_rpow]
    have hsqrt15 : Real.sqrt 5 * Real.sqrt 3 = Real.sqrt 15 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    simp only [Pi.div_apply]
    rw [hpow3]
    have h3ne : (3 : ℝ) ^ n ≠ 0 := by positivity
    have hnne : (n : ℝ) ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hpine : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h15ne : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h3ne, hnne, hpine, h15ne]
    rw [mul_assoc, hsqrt15]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h3 : 0 < (3 : ℝ) ^ ((n : ℝ) + 1 / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hnp : 0 < (n : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    positivity
