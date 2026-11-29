import OMAStatements.S_oeis_a188115

/-!
# Proof of OEIS A188115 Asymptotic Formula

We prove that `a(n) ~ sqrt(3) * 4^n / (π * n^2)` as `n → ∞`, where `a(n)` is the number
of `n`-element subsets of `{-n, ..., n} \ {0}` with sum zero.

## Method
1. **Exact 2D Fourier representation**: With
   `P n θ φ := ∏ k ∈ Finset.Icc 1 n, (cos θ + cos (k * φ)) / 2`,
   we show `(a n : ℝ) = (4^n / (4 * π^2)) * ∫ θ in (-π)..π, ∫ φ in (-π)..π, P n θ φ`.
2. **Central box limit**: On `[-1/2, 1/2] × [-1/(2n), 1/(2n)]`, rescaling
   `θ = u / √n`, `φ = v / (n * √n)` yields pointwise convergence to
   `exp(-u^2 / 4 - v^2 / 12)` with uniform Gaussian domination `exp(-u^2 / 6 - v^2 / 18)`.
   Two 1D dominated convergence applications and `integral_gaussian` give limit `4 * √3 * π`.
3. **Exponential tail decay**: Outside the central box, `|P n θ φ| ≤ exp(-n / 100000)`
   for `n ≥ 32`, so the tail integral multiplied by `n^2` tends to `0`.
-/

namespace OMA.P_oeis_a188115

open Real MeasureTheory Filter Topology BigOperators

/-- The real Fourier kernel for A188115. -/
noncomputable def P (n : ℕ) (θ φ : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, ((Real.cos θ + Real.cos ((k : ℝ) * φ)) / 2)

/-! ### Step 1: Exact 2D Fourier Integral Representation -/

private lemma integral_exp_I_mul_int (m : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · have hne : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) / (Complex.I * (m : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (m : ℂ) * (x : ℂ)) (Complex.I * (m : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (m : ℂ))
      have h2 := h1.cexp.div_const (Complex.I * (m : ℂ))
      simpa [mul_div_cancel_right₀ _ hne] using h2
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)))
        volume (-Real.pi) Real.pi := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, sub_self]

private lemma single_factor_identity (θ α : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) *
      (1 + Complex.exp (Complex.I * ((θ : ℂ) + (α : ℂ)))) *
      (1 + Complex.exp (Complex.I * ((θ : ℂ) - (α : ℂ)))) =
    ((4 * ((Real.cos θ + Real.cos α) / 2) : ℝ) : ℂ) := by
  push_cast
  rw [Complex.cos, Complex.cos]
  have h1 : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((θ : ℂ) + (α : ℂ))) =
      Complex.exp ((α : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((θ : ℂ) - (α : ℂ))) =
      Complex.exp (-(α : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h3 : Complex.exp (-Complex.I * (θ : ℂ)) *
      (Complex.exp (Complex.I * ((θ : ℂ) + (α : ℂ))) * Complex.exp (Complex.I * ((θ : ℂ) - (α : ℂ)))) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have h4 : Complex.exp (-Complex.I * (θ : ℂ)) = Complex.exp (-(θ : ℂ) * Complex.I) := by
    congr 1; ring
  linear_combination h1 + h2 + h3 + h4

private lemma prod_erased_Icc_eq (n : ℕ) (f : ℤ → ℂ) :
    ∏ x ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0, f x =
      ∏ k ∈ Finset.Icc 1 n, (f (k : ℤ) * f (-(k : ℤ))) := by
  have hdisj : Disjoint (Finset.image (fun k : ℕ => (k : ℤ)) (Finset.Icc 1 n))
      (Finset.image (fun k : ℕ => -(k : ℤ)) (Finset.Icc 1 n)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨k2, hk2, h⟩
    have h1 : 1 ≤ k1 := (Finset.mem_Icc.mp hk1).1
    have h2 : 1 ≤ k2 := (Finset.mem_Icc.mp hk2).1
    omega
  have hunion : (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0 =
      Finset.image (fun k : ℕ => (k : ℤ)) (Finset.Icc 1 n) ∪
      Finset.image (fun k : ℕ => -(k : ℤ)) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hx0, hlo, hhi⟩
      by_cases hpos : 0 < x
      · left
        refine ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
      · right
        refine ⟨(-x).toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨k, ⟨hk1, hkn⟩, rfl⟩ | ⟨k, ⟨hk1, hkn⟩, rfl⟩) <;> omega
  rw [hunion, Finset.prod_union hdisj]
  rw [Finset.prod_image (fun a _ b _ h => by omega)]
  rw [Finset.prod_image (fun a _ b _ h => by omega)]
  rw [← Finset.prod_mul_distrib]

private lemma fourier_kernel_identity (n : ℕ) (θ φ : ℝ) :
    Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
      ∏ x ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0,
        (1 + Complex.exp (Complex.I * ((θ : ℂ) + (x : ℂ) * (φ : ℂ)))) =
    (((4 : ℝ) ^ n * P n θ φ : ℝ) : ℂ) := by
  rw [prod_erased_Icc_eq]
  have hexp_prod : Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
      ∏ _k ∈ Finset.Icc 1 n, Complex.exp (-Complex.I * (θ : ℂ)) := by
    rw [Finset.prod_const, Nat.card_Icc, add_tsub_cancel_right, ← Complex.exp_nat_mul]
    congr 1; ring
  rw [hexp_prod, ← Finset.prod_mul_distrib]
  have hP : (((4 : ℝ) ^ n * P n θ φ : ℝ) : ℂ) =
      ∏ k ∈ Finset.Icc 1 n, ((4 * ((Real.cos θ + Real.cos ((k : ℝ) * φ)) / 2) : ℝ) : ℂ) := by
    unfold P
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, add_tsub_cancel_right]
  rw [hP]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← mul_assoc]
  have h := single_factor_identity θ ((k : ℝ) * φ)
  have h1 : Complex.I * ((θ : ℂ) + ((k : ℤ) : ℂ) * (φ : ℂ)) =
      Complex.I * ((θ : ℂ) + (((k : ℝ) * φ : ℝ) : ℂ)) := by push_cast; ring
  have h2 : Complex.I * ((θ : ℂ) + ((-(k : ℤ) : ℤ) : ℂ) * (φ : ℂ)) =
      Complex.I * ((θ : ℂ) - (((k : ℝ) * φ : ℝ) : ℂ)) := by push_cast; ring
  rw [h1, h2]
  exact h

private lemma a_eq_integral (n : ℕ) :
    (OMA.S_oeis_a188115.a n : ℝ) =
      ((4 : ℝ) ^ n / (4 * Real.pi ^ 2)) *
        ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, P n θ φ := by
  set S : Finset ℤ := (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0
  have hterm : ∀ θ φ : ℝ,
      (((4 : ℝ) ^ n * P n θ φ : ℝ) : ℂ) =
        ∑ s ∈ S.powerset,
          Complex.exp (Complex.I * (((s.card : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * ((∑ x ∈ s, x : ℤ) : ℂ) * (φ : ℂ)) := by
    intro θ φ
    rw [← fourier_kernel_identity n θ φ, Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum]
    push_cast
    ring
  have h_inner : ∀ θ : ℝ,
      ∫ φ in (-Real.pi)..Real.pi, (((4 : ℝ) ^ n * P n θ φ : ℝ) : ℂ) =
        ∑ s ∈ S.powerset,
          Complex.exp (Complex.I * (((s.card : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
          (if ∑ x ∈ s, x = 0 then (2 * Real.pi : ℂ) else 0) := by
    intro θ
    simp_rw [hterm θ]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_int]
    · intro s _
      apply Continuous.intervalIntegrable
      fun_prop
  have h_outer :
      ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, (((4 : ℝ) ^ n * P n θ φ : ℝ) : ℂ) =
        (4 * Real.pi ^ 2 : ℂ) * (OMA.S_oeis_a188115.a n : ℂ) := by
    simp_rw [h_inner]
    rw [intervalIntegral.integral_finsetSum]
    · have hsum : ∀ s ∈ S.powerset,
          ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * (((s.card : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
              (if ∑ x ∈ s, x = 0 then (2 * Real.pi : ℂ) else 0) =
          if s.card = n ∧ ∑ x ∈ s, x = 0 then (4 * Real.pi ^ 2 : ℂ) else 0 := by
        intro s _
        rw [intervalIntegral.integral_mul_const, integral_exp_I_mul_int]
        have hcard : ((s.card : ℤ) - (n : ℤ) = 0) ↔ s.card = n := by omega
        by_cases h1 : s.card = n <;> by_cases h2 : ∑ x ∈ s, x = 0 <;> simp [hcard, h1, h2]
        ring
      rw [Finset.sum_congr rfl hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      unfold OMA.S_oeis_a188115.a
      congr 2
      ext s
      simp [S, Finset.mem_powersetCard]
      tauto
    · intro s _
      apply Continuous.intervalIntegrable
      fun_prop
  have h_real :
      (4 : ℝ) ^ n * ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, P n θ φ =
        (4 * Real.pi ^ 2) * (OMA.S_oeis_a188115.a n : ℝ) := by
    have h1 : ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, (((4 : ℝ) ^ n * P n θ φ : ℝ) : ℂ) =
        (((4 : ℝ) ^ n * ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, P n θ φ : ℝ) : ℂ) := by
      simp_rw [intervalIntegral.integral_ofReal]
      congr 1
      simp_rw [intervalIntegral.integral_const_mul]
    rw [h1] at h_outer
    have h2 : (((4 : ℝ) ^ n * ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, P n θ φ : ℝ) : ℂ) =
        (((4 * Real.pi ^ 2) * (OMA.S_oeis_a188115.a n : ℝ) : ℝ) : ℂ) := by
      simpa using h_outer
    exact Complex.ofReal_injective h2
  have hpi : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, h_real, mul_div_cancel_left₀ _ hpi]

/-! ### Elementary Calculus Inequalities -/

private lemma cos_le_one_sub_sq_div_two_add_pow_four (t : ℝ) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  suffices h : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x by
    rcases le_total 0 t with ht | ht
    · linarith [h t ht]
    · have := h (-t) (neg_nonneg.mpr ht)
      rw [Real.cos_neg] at this
      linarith
  intro x hx
  have hf1 : ∀ y : ℝ, 0 ≤ y → 0 ≤ -y + y ^ 3 / 6 + Real.sin y := by
    intro y hy
    have hmono : MonotoneOn (fun z => -z + z ^ 3 / 6 + Real.sin z) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro z _
        have hd : HasDerivAt (fun z => -z + z ^ 3 / 6 + Real.sin z) (-1 + z ^ 2 / 2 + Real.cos z) z := by
          have h1 := ((hasDerivAt_id' z).neg.add ((hasDerivAt_pow 3 z).div_const 6)).add (Real.hasDerivAt_sin z)
          refine h1.congr_deriv ?_
          norm_num
          ring
        rw [hd.deriv]
        linarith [Real.one_sub_sq_div_two_le_cos (x := z)]
    have := hmono (le_refl (0 : ℝ)) hy hy
    simpa using this
  have hmono2 : MonotoneOn (fun z => 1 - z ^ 2 / 2 + z ^ 4 / 24 - Real.cos z) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro z hz
      rw [interior_Ici] at hz
      have hd : HasDerivAt (fun z => 1 - z ^ 2 / 2 + z ^ 4 / 24 - Real.cos z)
          (-z + z ^ 3 / 6 + Real.sin z) z := by
        have h1 := (((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_pow 2 z).div_const 2)).add
          ((hasDerivAt_pow 4 z).div_const 24)).sub (Real.hasDerivAt_cos z)
        refine h1.congr_deriv ?_
        norm_num
        ring
      rw [hd.deriv]
      exact hf1 z (le_of_lt hz)
  have := hmono2 (le_refl (0 : ℝ)) hx hx
  simpa using this

private lemma cos_le_one_sub_sq_div_three {t : ℝ} (ht : |t| ≤ 1 / 2) :
    Real.cos t ≤ 1 - t ^ 2 / 3 := by
  have h1 := cos_le_one_sub_sq_div_two_add_pow_four t
  have h2 : t ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp ht]
  nlinarith [sq_nonneg t]

private lemma neg_sub_sq_le_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x - x ^ 2 ≤ Real.log (1 - x) := by
  have hderiv : ∀ z : ℝ, 1 - z ≠ 0 →
      HasDerivAt (fun w => Real.log (1 - w) + w + w ^ 2) (-1 / (1 - z) + 1 + 2 * z) z := by
    intro z hpos
    have hsub : HasDerivAt (fun w : ℝ => 1 - w) (-1) z := by
      refine ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)).congr_deriv ?_
      ring
    have hlog : HasDerivAt (fun w : ℝ => Real.log (1 - w)) (-1 / (1 - z)) z :=
      hsub.log hpos
    have h1 := (hlog.add (hasDerivAt_id' z)).add (hasDerivAt_pow 2 z)
    refine h1.congr_deriv ?_
    norm_num
  have hmono : MonotoneOn (fun z => Real.log (1 - z) + z + z ^ 2) (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · apply ContinuousOn.add
      · apply ContinuousOn.add
        · refine ContinuousOn.log (by fun_prop) fun z hz => ?_
          linarith [hz.2]
        · fun_prop
      · fun_prop
    · intro z hz
      rw [interior_Icc] at hz
      exact (hderiv z (by linarith [hz.2])).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      have hpos : 0 < 1 - z := by linarith [hz.2]
      rw [(hderiv z hpos.ne').deriv]
      have hnum : 0 ≤ z * (1 - 2 * z) := mul_nonneg (le_of_lt hz.1) (by linarith [hz.2])
      have heq : -1 / (1 - z) + 1 + 2 * z = z * (1 - 2 * z) / (1 - z) := by
        field_simp [hpos.ne']; ring
      rw [heq]
      exact div_nonneg hnum hpos.le
  have := hmono ⟨le_refl 0, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simp only [sub_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at this
  linarith

private lemma half_le_sin_of_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.sin x := by
  have hmono : MonotoneOn (fun z => Real.sin z - z / 2) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · fun_prop
    · fun_prop
    · intro z hz
      rw [interior_Icc] at hz
      have hd : HasDerivAt (fun w : ℝ => Real.sin w - w / 2) (Real.cos z - 1 / 2) z :=
        (Real.hasDerivAt_sin z).sub ((hasDerivAt_id' z).div_const 2)
      rw [hd.deriv]
      have hsq : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
      linarith [Real.one_sub_sq_div_two_le_cos (x := z)]
  have := hmono ⟨le_refl 0, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simp only [Real.sin_zero, zero_div, sub_self] at this
  linarith

private lemma sum_sq_Icc (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    rw [ih]
    push_cast
    ring

/-! ### Step 2: Pointwise Limit After Rescaling -/

private lemma tendsto_P_scaled (u v : ℝ) :
    Tendsto (fun n : ℕ => P n (u / Real.sqrt n) (v / ((n : ℝ) * Real.sqrt n)))
      atTop (nhds (Real.exp (-u ^ 2 / 4 - v ^ 2 / 12))) := by
  set M : ℝ := u ^ 2 + v ^ 2 + 1
  have hM : 0 < M := by positivity
  have hlog : Tendsto (fun n : ℕ =>
      ∑ k ∈ Finset.Icc 1 n,
        Real.log ((Real.cos (u / Real.sqrt n) +
          Real.cos ((k : ℝ) * (v / ((n : ℝ) * Real.sqrt n)))) / 2))
      atTop (nhds (-u ^ 2 / 4 - v ^ 2 / 12)) := by
    have hmain : Tendsto (fun n : ℕ =>
        -(u ^ 2 / 4 + v ^ 2 / (4 * (n : ℝ) ^ 3) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2))
        atTop (nhds (-u ^ 2 / 4 - v ^ 2 / 12)) := by
      have hsum_lim : Tendsto (fun n : ℕ =>
          (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2) / (n : ℝ) ^ 3) atTop (nhds (1 / 3)) := by
        have hrew : ∀ᶠ n : ℕ in atTop,
            (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2) / (n : ℝ) ^ 3 =
              (1 + 1 / (n : ℝ)) * (2 + 1 / (n : ℝ)) / 6 := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          rw [sum_sq_Icc]
          have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn']
        rw [tendsto_congr' hrew]
        have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds 0) :=
          tendsto_one_div_atTop_nhds_zero_nat
        have hlim : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) * (2 + 1 / (n : ℝ)) / 6)
            atTop (nhds (((1 : ℝ) + 0) * (2 + 0) / 6)) :=
          ((tendsto_const_nhds.add hinv).mul (tendsto_const_nhds.add hinv)).div_const 6
        convert hlim using 1
        norm_num
      have h1 : Tendsto (fun n : ℕ =>
          -(u ^ 2 / 4 + (v ^ 2 / 4) * ((∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2) / (n : ℝ) ^ 3)))
          atTop (nhds (-(u ^ 2 / 4 + (v ^ 2 / 4) * (1 / 3)))) :=
        ((tendsto_const_nhds.add (tendsto_const_nhds.mul hsum_lim)).neg)
      have h2 : -(u ^ 2 / 4 + (v ^ 2 / 4) * (1 / 3)) = -u ^ 2 / 4 - v ^ 2 / 12 := by ring
      rw [h2] at h1
      refine h1.congr fun n => ?_
      ring
    have herr : Tendsto (fun n : ℕ => M ^ 2 / (n : ℝ)) atTop (nhds 0) := by
      have h := tendsto_one_div_atTop_nhds_zero_nat.const_mul (M ^ 2)
      rw [mul_zero] at h
      refine h.congr fun n => ?_
      ring
    have hlo_lim : Tendsto (fun n : ℕ =>
        -(u ^ 2 / 4 + v ^ 2 / (4 * (n : ℝ) ^ 3) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2) - M ^ 2 / (n : ℝ))
        atTop (nhds (-u ^ 2 / 4 - v ^ 2 / 12)) := by
      simpa using hmain.sub herr
    have hhi_lim : Tendsto (fun n : ℕ =>
        -(u ^ 2 / 4 + v ^ 2 / (4 * (n : ℝ) ^ 3) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2) + M ^ 2 / (n : ℝ))
        atTop (nhds (-u ^ 2 / 4 - v ^ 2 / 12)) := by
      simpa using hmain.add herr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (Nat.ceil (4 * M) + 1)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn_ge : 4 * M ≤ (n : ℝ) := by
        have h1 : (Nat.ceil (4 * M) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (4 * M) ≤ n)
        exact le_trans (Nat.le_ceil _) h1
      have hθsq : (u / Real.sqrt n) ^ 2 = u ^ 2 / (n : ℝ) := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]
      have hsum_x : ∑ k ∈ Finset.Icc 1 n,
          (((u / Real.sqrt n) ^ 2 + ((k : ℝ) * (v / ((n : ℝ) * Real.sqrt n))) ^ 2) / 4) =
          u ^ 2 / 4 + v ^ 2 / (4 * (n : ℝ) ^ 3) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 := by
        have hterm' : ∀ k ∈ Finset.Icc 1 n,
            ((u / Real.sqrt n) ^ 2 + ((k : ℝ) * (v / ((n : ℝ) * Real.sqrt n))) ^ 2) / 4 =
              u ^ 2 / (4 * (n : ℝ)) + (v ^ 2 / (4 * (n : ℝ) ^ 3)) * (k : ℝ) ^ 2 := by
          intro k _
          rw [hθsq, mul_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
          field_simp [hn_pos.ne']
        rw [Finset.sum_congr rfl hterm', Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
          add_tsub_cancel_right, nsmul_eq_mul, ← Finset.mul_sum]
        field_simp [hn_pos.ne']
      rw [← hsum_x]
      have hle : ∑ k ∈ Finset.Icc 1 n,
          (-(((u / Real.sqrt n) ^ 2 + ((k : ℝ) * (v / ((n : ℝ) * Real.sqrt n))) ^ 2) / 4) -
            M ^ 2 / (n : ℝ) ^ 2) ≤
          ∑ k ∈ Finset.Icc 1 n,
            Real.log ((Real.cos (u / Real.sqrt n) +
              Real.cos ((k : ℝ) * (v / ((n : ℝ) * Real.sqrt n)))) / 2) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_le : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        set θ := u / Real.sqrt n
        set α := (k : ℝ) * (v / ((n : ℝ) * Real.sqrt n))
        set x := (θ ^ 2 + α ^ 2) / 4
        set y := 1 - (Real.cos θ + Real.cos α) / 2
        have hαsq : α ^ 2 ≤ v ^ 2 / (n : ℝ) := by
          have h1 : α ^ 2 = ((k : ℝ) / n) ^ 2 * (v ^ 2 / (n : ℝ)) := by
            simp only [α]
            rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
            field_simp [hn_pos.ne']
          rw [h1]
          have h2 : ((k : ℝ) / n) ^ 2 ≤ 1 := by
            have hkn : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr hk_le
            nlinarith [div_nonneg hk_nonneg hn_pos.le]
          nlinarith [div_nonneg (sq_nonneg v) hn_pos.le]
        have hx_le : x ≤ M / (4 * (n : ℝ)) := by
          simp only [x, M]
          rw [hθsq]
          have hsum_le : u ^ 2 / (n : ℝ) + α ^ 2 ≤ (u ^ 2 + v ^ 2 + 1) / (n : ℝ) := by
            have := add_le_add_left hαsq (u ^ 2 / (n : ℝ))
            have h0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
            linarith [add_div (u ^ 2) (v ^ 2) (n : ℝ), add_div (u ^ 2 + v ^ 2) 1 (n : ℝ)]
          have hdiv4 : (u ^ 2 + v ^ 2 + 1) / (4 * (n : ℝ)) = ((u ^ 2 + v ^ 2 + 1) / (n : ℝ)) / 4 := by ring
          linarith
        have hy_nonneg : 0 ≤ y := by
          simp only [y]
          linarith [Real.cos_le_one θ, Real.cos_le_one α]
        have hy_le_x : y ≤ x := by
          simp only [y, x]
          linarith [Real.one_sub_sq_div_two_le_cos (x := θ), Real.one_sub_sq_div_two_le_cos (x := α)]
        have hy_half : y ≤ 1 / 2 := by
          have : M / (4 * (n : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith
        have hlog_lb := neg_sub_sq_le_log_one_sub hy_nonneg hy_half
        rw [show 1 - y = (Real.cos θ + Real.cos α) / 2 by simp [y]] at hlog_lb
        have hy_sq : y ^ 2 ≤ M ^ 2 / (n : ℝ) ^ 2 := by
          have hy_le_M : y ≤ M / (n : ℝ) := by
            have : M / (4 * (n : ℝ)) ≤ M / (n : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hn_pos]
              nlinarith
            linarith
          calc y ^ 2 ≤ (M / (n : ℝ)) ^ 2 := by nlinarith
            _ = M ^ 2 / (n : ℝ) ^ 2 := by ring
        linarith
      refine le_trans ?_ hle
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Nat.card_Icc,
        add_tsub_cancel_right, nsmul_eq_mul]
      have : (n : ℝ) * (M ^ 2 / (n : ℝ) ^ 2) = M ^ 2 / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    · filter_upwards [eventually_ge_atTop (Nat.ceil (4 * M) + 1)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn_ge : 4 * M ≤ (n : ℝ) := by
        have h1 : (Nat.ceil (4 * M) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (4 * M) ≤ n)
        exact le_trans (Nat.le_ceil _) h1
      have hθsq : (u / Real.sqrt n) ^ 2 = u ^ 2 / (n : ℝ) := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]
      have hsum_x : ∑ k ∈ Finset.Icc 1 n,
          (((u / Real.sqrt n) ^ 2 + ((k : ℝ) * (v / ((n : ℝ) * Real.sqrt n))) ^ 2) / 4) =
          u ^ 2 / 4 + v ^ 2 / (4 * (n : ℝ) ^ 3) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 := by
        have hterm' : ∀ k ∈ Finset.Icc 1 n,
            ((u / Real.sqrt n) ^ 2 + ((k : ℝ) * (v / ((n : ℝ) * Real.sqrt n))) ^ 2) / 4 =
              u ^ 2 / (4 * (n : ℝ)) + (v ^ 2 / (4 * (n : ℝ) ^ 3)) * (k : ℝ) ^ 2 := by
          intro k _
          rw [hθsq, mul_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
          field_simp [hn_pos.ne']
        rw [Finset.sum_congr rfl hterm', Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
          add_tsub_cancel_right, nsmul_eq_mul, ← Finset.mul_sum]
        field_simp [hn_pos.ne']
      rw [← hsum_x]
      have hle : ∑ k ∈ Finset.Icc 1 n,
            Real.log ((Real.cos (u / Real.sqrt n) +
              Real.cos ((k : ℝ) * (v / ((n : ℝ) * Real.sqrt n)))) / 2) ≤
          ∑ k ∈ Finset.Icc 1 n,
            (-(((u / Real.sqrt n) ^ 2 + ((k : ℝ) * (v / ((n : ℝ) * Real.sqrt n))) ^ 2) / 4) +
              M ^ 2 / (n : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_le : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        set θ := u / Real.sqrt n
        set α := (k : ℝ) * (v / ((n : ℝ) * Real.sqrt n))
        have hαsq : α ^ 2 ≤ v ^ 2 / (n : ℝ) := by
          have h1 : α ^ 2 = ((k : ℝ) / n) ^ 2 * (v ^ 2 / (n : ℝ)) := by
            simp only [α]
            rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
            field_simp [hn_pos.ne']
          rw [h1]
          have h2 : ((k : ℝ) / n) ^ 2 ≤ 1 := by
            have hkn : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr hk_le
            nlinarith [div_nonneg hk_nonneg hn_pos.le]
          nlinarith [div_nonneg (sq_nonneg v) hn_pos.le]
        have hpos : 0 < (Real.cos θ + Real.cos α) / 2 := by
          have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
          have h2 := Real.one_sub_sq_div_two_le_cos (x := α)
          have h3 : θ ^ 2 + α ^ 2 ≤ M / (n : ℝ) := by
            rw [hθsq]
            have := add_le_add_left hαsq (u ^ 2 / (n : ℝ))
            have h0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
            linarith [add_div (u ^ 2) (v ^ 2) (n : ℝ), add_div (u ^ 2 + v ^ 2) 1 (n : ℝ)]
          have h4 : M / (n : ℝ) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ hn_pos (by norm_num)]
            linarith
          linarith
        have hlog_ub := Real.log_le_sub_one_of_pos hpos
        have hcos1 := cos_le_one_sub_sq_div_two_add_pow_four θ
        have hcos2 := cos_le_one_sub_sq_div_two_add_pow_four α
        have h4pow : (θ ^ 4 + α ^ 4) / 48 ≤ M ^ 2 / (n : ℝ) ^ 2 := by
          have hθ4 : θ ^ 4 ≤ M ^ 2 / (n : ℝ) ^ 2 := by
            have h1 : θ ^ 2 ≤ M / (n : ℝ) := by
              rw [hθsq]
              exact div_le_div_of_nonneg_right (by simp only [M]; linarith [sq_nonneg v]) hn_pos.le
            calc θ ^ 4 = (θ ^ 2) ^ 2 := by ring
              _ ≤ (M / (n : ℝ)) ^ 2 := by nlinarith [sq_nonneg θ]
              _ = M ^ 2 / (n : ℝ) ^ 2 := by ring
          have hα4 : α ^ 4 ≤ M ^ 2 / (n : ℝ) ^ 2 := by
            have h1 : α ^ 2 ≤ M / (n : ℝ) :=
              le_trans hαsq (div_le_div_of_nonneg_right (by simp only [M]; linarith [sq_nonneg u]) hn_pos.le)
            calc α ^ 4 = (α ^ 2) ^ 2 := by ring
              _ ≤ (M / (n : ℝ)) ^ 2 := by nlinarith [sq_nonneg α]
              _ = M ^ 2 / (n : ℝ) ^ 2 := by ring
          linarith [show (0 : ℝ) ≤ M ^ 2 / (n : ℝ) ^ 2 by positivity]
        linarith
      refine le_trans hle ?_
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Nat.card_Icc,
        add_tsub_cancel_right, nsmul_eq_mul]
      have : (n : ℝ) * (M ^ 2 / (n : ℝ) ^ 2) = M ^ 2 / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
  have hexp := (Real.continuous_exp.tendsto _).comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil (4 * M) + 1)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge : 4 * M ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (4 * M) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (4 * M) ≤ n)
    exact le_trans (Nat.le_ceil _) h1
  show Real.exp (∑ k ∈ Finset.Icc 1 n, _) = P n _ _
  rw [Real.exp_sum]
  unfold P
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Real.exp_log]
  have hk_le : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set θ := u / Real.sqrt n
  set α := (k : ℝ) * (v / ((n : ℝ) * Real.sqrt n))
  have hθsq : θ ^ 2 = u ^ 2 / (n : ℝ) := by simp [θ, div_pow, Real.sq_sqrt hn_pos.le]
  have hαsq : α ^ 2 ≤ v ^ 2 / (n : ℝ) := by
    have h1 : α ^ 2 = ((k : ℝ) / n) ^ 2 * (v ^ 2 / (n : ℝ)) := by
      simp only [α]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
    rw [h1]
    have h2 : ((k : ℝ) / n) ^ 2 ≤ 1 := by
      have hkn : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr hk_le
      nlinarith [div_nonneg hk_nonneg hn_pos.le]
    nlinarith [div_nonneg (sq_nonneg v) hn_pos.le]
  have h3 : θ ^ 2 + α ^ 2 ≤ M / (n : ℝ) := by
    rw [hθsq]
    have := add_le_add_left hαsq (u ^ 2 / (n : ℝ))
    have h0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith [add_div (u ^ 2) (v ^ 2) (n : ℝ), add_div (u ^ 2 + v ^ 2) 1 (n : ℝ)]
  have h4 : M / (n : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    linarith
  linarith [Real.one_sub_sq_div_two_le_cos (x := θ), Real.one_sub_sq_div_two_le_cos (x := α)]

/-! ### Step 3: Gaussian Domination and Central Box Limit -/

private lemma P_nonneg_and_le_gaussian {n : ℕ} {θ φ : ℝ}
    (hθ : |θ| ≤ 1 / 2) (hφ : |φ| ≤ 1 / (2 * (n : ℝ))) :
    0 ≤ P n θ φ ∧ P n θ φ ≤ Real.exp (-(n : ℝ) * θ ^ 2 / 6 - (n : ℝ) ^ 3 * φ ^ 2 / 18) := by
  have hfactor : ∀ k ∈ Finset.Icc 1 n,
      0 ≤ (Real.cos θ + Real.cos ((k : ℝ) * φ)) / 2 ∧
      (Real.cos θ + Real.cos ((k : ℝ) * φ)) / 2 ≤
        Real.exp (-(θ ^ 2 + ((k : ℝ) * φ) ^ 2) / 6) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have hn_pos : (0 : ℝ) < n := by
      have := (Finset.mem_Icc.mp hk).1
      have := (Finset.mem_Icc.mp hk).2
      exact_mod_cast (by omega : 0 < n)
    have hkφ : |(k : ℝ) * φ| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      calc (k : ℝ) * |φ| ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) :=
            mul_le_mul hk_le hφ (abs_nonneg φ) hn_pos.le
        _ = 1 / 2 := by field_simp [hn_pos.ne']
    constructor
    · have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
      have h2 := Real.one_sub_sq_div_two_le_cos (x := (k : ℝ) * φ)
      have hθsq : θ ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hθ]
      have hαsq : ((k : ℝ) * φ) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hkφ]
      linarith
    · have h1 := cos_le_one_sub_sq_div_three hθ
      have h2 := cos_le_one_sub_sq_div_three hkφ
      have h3 := Real.add_one_le_exp (-(θ ^ 2 + ((k : ℝ) * φ) ^ 2) / 6)
      linarith
  constructor
  · exact Finset.prod_nonneg fun k hk => (hfactor k hk).1
  · calc P n θ φ
        ≤ ∏ k ∈ Finset.Icc 1 n, Real.exp (-(θ ^ 2 + ((k : ℝ) * φ) ^ 2) / 6) :=
          Finset.prod_le_prod (fun k hk => (hfactor k hk).1) (fun k hk => (hfactor k hk).2)
      _ = Real.exp (∑ k ∈ Finset.Icc 1 n, (-(θ ^ 2 + ((k : ℝ) * φ) ^ 2) / 6)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (-(n : ℝ) * θ ^ 2 / 6 - (n : ℝ) ^ 3 * φ ^ 2 / 18) := by
          apply Real.exp_le_exp.mpr
          have hsum : ∑ k ∈ Finset.Icc 1 n, (-(θ ^ 2 + ((k : ℝ) * φ) ^ 2) / 6) =
              -(n : ℝ) * θ ^ 2 / 6 - (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2) * φ ^ 2 / 6 := by
            have : ∀ k ∈ Finset.Icc 1 n,
                -(θ ^ 2 + ((k : ℝ) * φ) ^ 2) / 6 = -θ ^ 2 / 6 - (k : ℝ) ^ 2 * (φ ^ 2 / 6) := by
              intro k _; ring
            rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
              add_tsub_cancel_right, nsmul_eq_mul, ← Finset.sum_mul]
            ring
          rw [hsum, sum_sq_Icc]
          have hge : (n : ℝ) ^ 3 / 3 ≤ (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          nlinarith [sq_nonneg φ]

private lemma central_box_tendsto :
    Tendsto (fun n : ℕ =>
      (n : ℝ) ^ 2 * ∫ θ in (-1 / 2 : ℝ)..(1 / 2),
        ∫ φ in (-1 / (2 * (n : ℝ)))..(1 / (2 * (n : ℝ))), P n θ φ)
      atTop (nhds (4 * Real.sqrt 3 * Real.pi)) := by
  let f : ℕ → ℝ → ℝ → ℝ := fun n u v =>
    (Set.Ioc (-Real.sqrt n / 2) (Real.sqrt n / 2)).indicator
      (fun v => P n (u / Real.sqrt n) (v / ((n : ℝ) * Real.sqrt n))) v
  let H : ℕ → ℝ → ℝ := fun n u =>
    (Set.Ioc (-Real.sqrt n / 2) (Real.sqrt n / 2)).indicator
      (fun u => ∫ v : ℝ, f n u v) u
  have hrewrite : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 * ∫ θ in (-1 / 2 : ℝ)..(1 / 2),
        ∫ φ in (-1 / (2 * (n : ℝ)))..(1 / (2 * (n : ℝ))), P n θ φ =
      ∫ u : ℝ, H n u := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hnsqrt_pos : 0 < (n : ℝ) * Real.sqrt n := mul_pos hn_pos hsqrt_pos
    have hinner : ∀ θ : ℝ,
        ∫ φ in (-1 / (2 * (n : ℝ)))..(1 / (2 * (n : ℝ))), P n θ φ =
          (1 / ((n : ℝ) * Real.sqrt n)) *
            ∫ v in (-Real.sqrt n / 2)..(Real.sqrt n / 2),
              P n θ (v / ((n : ℝ) * Real.sqrt n)) := by
      intro θ
      have hsub := intervalIntegral.integral_comp_div
        (f := fun φ => P n θ φ) (a := -Real.sqrt n / 2) (b := Real.sqrt n / 2)
        (c := (n : ℝ) * Real.sqrt n) hnsqrt_pos.ne'
      have ha : (-Real.sqrt n / 2) / ((n : ℝ) * Real.sqrt n) = -1 / (2 * (n : ℝ)) := by
        field_simp [hsqrt_pos.ne', hn_pos.ne']
      have hb : (Real.sqrt n / 2) / ((n : ℝ) * Real.sqrt n) = 1 / (2 * (n : ℝ)) := by
        field_simp [hsqrt_pos.ne', hn_pos.ne']
      simp only [smul_eq_mul, ha, hb] at hsub
      rw [hsub]
      field_simp [hnsqrt_pos.ne']
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul]
    have houter :
        ∫ θ in (-1 / 2 : ℝ)..(1 / 2),
          ∫ v in (-Real.sqrt n / 2)..(Real.sqrt n / 2),
            P n θ (v / ((n : ℝ) * Real.sqrt n)) =
        (1 / Real.sqrt n) *
          ∫ u in (-Real.sqrt n / 2)..(Real.sqrt n / 2),
            ∫ v in (-Real.sqrt n / 2)..(Real.sqrt n / 2),
              P n (u / Real.sqrt n) (v / ((n : ℝ) * Real.sqrt n)) := by
      have hsub := intervalIntegral.integral_comp_div
        (f := fun θ => ∫ v in (-Real.sqrt n / 2)..(Real.sqrt n / 2),
          P n θ (v / ((n : ℝ) * Real.sqrt n)))
        (a := -Real.sqrt n / 2) (b := Real.sqrt n / 2) (c := Real.sqrt n) hsqrt_pos.ne'
      have ha : (-Real.sqrt n / 2) / Real.sqrt n = -1 / 2 := by field_simp [hsqrt_pos.ne']
      have hb : (Real.sqrt n / 2) / Real.sqrt n = 1 / 2 := by field_simp [hsqrt_pos.ne']
      simp only [smul_eq_mul, ha, hb] at hsub
      rw [hsub]
      field_simp [hsqrt_pos.ne']
    rw [houter]
    have hcoeff : (n : ℝ) ^ 2 * ((1 / ((n : ℝ) * Real.sqrt n)) * (1 / Real.sqrt n)) = 1 := by
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      field_simp [hn_pos.ne', hsqrt_pos.ne']
      rw [hsq]
    rw [show (n : ℝ) ^ 2 * (1 / ((n : ℝ) * Real.sqrt n) * (1 / Real.sqrt n *
          ∫ u in (-Real.sqrt n / 2)..(Real.sqrt n / 2),
            ∫ v in (-Real.sqrt n / 2)..(Real.sqrt n / 2),
              P n (u / Real.sqrt n) (v / ((n : ℝ) * Real.sqrt n)))) =
        ((n : ℝ) ^ 2 * ((1 / ((n : ℝ) * Real.sqrt n)) * (1 / Real.sqrt n))) *
          ∫ u in (-Real.sqrt n / 2)..(Real.sqrt n / 2),
            ∫ v in (-Real.sqrt n / 2)..(Real.sqrt n / 2),
              P n (u / Real.sqrt n) (v / ((n : ℝ) * Real.sqrt n)) by ring]
    rw [hcoeff, one_mul]
    have hle : -Real.sqrt n / 2 ≤ Real.sqrt n / 2 := by linarith
    simp only [H, f]
    rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1; ext u
    by_cases hu : u ∈ Set.Ioc (-Real.sqrt n / 2) (Real.sqrt n / 2)
    · simp only [Set.indicator_of_mem hu]
      rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_indicator measurableSet_Ioc]
    · simp [Set.indicator_of_notMem hu]
  rw [tendsto_congr' hrewrite]
  have hbound : ∀ (n : ℕ), 1 ≤ n → ∀ u v : ℝ,
      u ∈ Set.Ioc (-Real.sqrt n / 2) (Real.sqrt n / 2) →
      ‖f n u v‖ ≤ Real.exp (-u ^ 2 / 6) * Real.exp (-v ^ 2 / 18) := by
    intro n hn u v hu
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    simp only [f]
    by_cases hv : v ∈ Set.Ioc (-Real.sqrt n / 2) (Real.sqrt n / 2)
    · rw [Set.indicator_of_mem hv, Real.norm_eq_abs]
      have hu_abs : |u / Real.sqrt n| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
        rw [abs_le]
        constructor <;> linarith [hu.1, hu.2]
      have hv_abs : |v / ((n : ℝ) * Real.sqrt n)| ≤ 1 / (2 * (n : ℝ)) := by
        rw [abs_div, abs_of_pos (mul_pos hn_pos hsqrt_pos), div_le_iff₀ (mul_pos hn_pos hsqrt_pos)]
        have : 1 / (2 * (n : ℝ)) * ((n : ℝ) * Real.sqrt n) = Real.sqrt n / 2 := by
          field_simp [hn_pos.ne']
        rw [this, abs_le]
        constructor <;> linarith [hv.1, hv.2]
      have hP := P_nonneg_and_le_gaussian (n := n) hu_abs hv_abs
      rw [abs_of_nonneg hP.1]
      refine le_trans hP.2 ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : (n : ℝ) * (u / Real.sqrt n) ^ 2 = u ^ 2 := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
      have h2 : (n : ℝ) ^ 3 * (v / ((n : ℝ) * Real.sqrt n)) ^ 2 = v ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
      linarith
    · rw [Set.indicator_of_notMem hv, norm_zero]
      positivity
  have hH_tendsto : ∀ u : ℝ,
      Tendsto (fun n : ℕ => H n u) atTop (nhds (∫ v : ℝ, Real.exp (-u ^ 2 / 4 - v ^ 2 / 12))) := by
    intro u
    have hinner_tendsto : Tendsto (fun n : ℕ => ∫ v : ℝ, f n u v) atTop
        (nhds (∫ v : ℝ, Real.exp (-u ^ 2 / 4 - v ^ 2 / 12))) := by
      have hN : ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, u ∈ Set.Ioc (-Real.sqrt n / 2) (Real.sqrt n / 2) := by
        refine ⟨Nat.ceil ((2 * |u| + 1) ^ 2) + 1, by omega, fun n hn => ?_⟩
        have h1 : (2 * |u| + 1) ^ 2 < (n : ℝ) := by
          have : (Nat.ceil ((2 * |u| + 1) ^ 2) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil ((2 * |u| + 1) ^ 2) < n)
          exact lt_of_le_of_lt (Nat.le_ceil _) this
        have h2 : 2 * |u| + 1 < Real.sqrt n := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * |u| + 1)]
          exact Real.sqrt_lt_sqrt (by positivity) h1
        have h3 : |u| < Real.sqrt n / 2 := by linarith
        exact ⟨by linarith [(abs_lt.mp h3).1], by linarith [(abs_lt.mp h3).2]⟩
      rcases hN with ⟨N, hN1, hNu⟩
      rw [← tendsto_add_atTop_iff_nat N]
      apply MeasureTheory.tendsto_integral_of_dominated_convergence
        (bound := fun v => Real.exp (-u ^ 2 / 6) * Real.exp (-v ^ 2 / 18))
      · intro k
        refine Measurable.aestronglyMeasurable ?_
        refine Measurable.indicator ?_ measurableSet_Ioc
        unfold P
        apply Continuous.measurable
        fun_prop
      · have hint : Integrable (fun v : ℝ => Real.exp (-(1 / 18 : ℝ) * v ^ 2)) volume :=
          integrable_exp_neg_mul_sq (by norm_num)
        convert hint.const_mul (Real.exp (-u ^ 2 / 6)) using 1
        ext v; congr 2; ring
      · intro k
        filter_upwards with v
        exact hbound (k + N) (by omega) u v (hNu (k + N) (by omega))
      · filter_upwards with v
        have hlim := (tendsto_P_scaled u v).comp (tendsto_add_atTop_nat N)
        refine hlim.congr' ?_
        have hMv : ∀ᶠ k : ℕ in atTop,
            v ∈ Set.Ioc (-Real.sqrt ((k + N : ℕ) : ℝ) / 2) (Real.sqrt ((k + N : ℕ) : ℝ) / 2) := by
          filter_upwards [eventually_ge_atTop (Nat.ceil ((2 * |v| + 1) ^ 2) + 1)] with k hk
          have h1 : (2 * |v| + 1) ^ 2 < ((k + N : ℕ) : ℝ) := by
            have : (Nat.ceil ((2 * |v| + 1) ^ 2) : ℝ) < ((k + N : ℕ) : ℝ) := by
              exact_mod_cast (by omega : Nat.ceil ((2 * |v| + 1) ^ 2) < k + N)
            exact lt_of_le_of_lt (Nat.le_ceil _) this
          have h2 : 2 * |v| + 1 < Real.sqrt ((k + N : ℕ) : ℝ) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * |v| + 1)]
            exact Real.sqrt_lt_sqrt (by positivity) h1
          have h3 : |v| < Real.sqrt ((k + N : ℕ) : ℝ) / 2 := by linarith
          exact ⟨by linarith [(abs_lt.mp h3).1], by linarith [(abs_lt.mp h3).2]⟩
        filter_upwards [hMv] with k hk
        simp only [f, Function.comp_apply, Set.indicator_of_mem hk]
    refine hinner_tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil ((2 * |u| + 1) ^ 2) + 1)] with n hn
    have h1 : (2 * |u| + 1) ^ 2 < (n : ℝ) := by
      have : (Nat.ceil ((2 * |u| + 1) ^ 2) : ℝ) < (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((2 * |u| + 1) ^ 2) < n)
      exact lt_of_le_of_lt (Nat.le_ceil _) this
    have h2 : 2 * |u| + 1 < Real.sqrt n := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * |u| + 1)]
      exact Real.sqrt_lt_sqrt (by positivity) h1
    have h3 : |u| < Real.sqrt n / 2 := by linarith
    have hu : u ∈ Set.Ioc (-Real.sqrt n / 2) (Real.sqrt n / 2) :=
      ⟨by linarith [(abs_lt.mp h3).1], by linarith [(abs_lt.mp h3).2]⟩
    simp only [H, Set.indicator_of_mem hu]
  have h_outer_tendsto :
      Tendsto (fun n : ℕ => ∫ u : ℝ, H n u) atTop
        (nhds (∫ u : ℝ, ∫ v : ℝ, Real.exp (-u ^ 2 / 4 - v ^ 2 / 12))) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    set C : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2 / 18)
    apply MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun u => C * Real.exp (-u ^ 2 / 6))
    · intro k
      refine Measurable.aestronglyMeasurable ?_
      refine Measurable.indicator ?_ measurableSet_Ioc
      have hmeas : Measurable (Function.uncurry (f (k + 1))) := by
        have hset : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Ioc (-Real.sqrt (k + 1 : ℕ) / 2) (Real.sqrt (k + 1 : ℕ) / 2)) :=
          MeasurableSet.univ.prod measurableSet_Ioc
        have hcont : Continuous (fun p : ℝ × ℝ =>
            P (k + 1) (p.1 / Real.sqrt (k + 1 : ℕ)) (p.2 / (((k + 1 : ℕ) : ℝ) * Real.sqrt (k + 1 : ℕ)))) := by
          unfold P; fun_prop
        have heq : Function.uncurry (f (k + 1)) =
            (Set.univ ×ˢ Set.Ioc (-Real.sqrt (k + 1 : ℕ) / 2) (Real.sqrt (k + 1 : ℕ) / 2)).indicator
              (fun p : ℝ × ℝ =>
                P (k + 1) (p.1 / Real.sqrt (k + 1 : ℕ)) (p.2 / (((k + 1 : ℕ) : ℝ) * Real.sqrt (k + 1 : ℕ)))) := by
          ext ⟨u, v⟩
          simp only [Function.uncurry, f]
          by_cases hv : v ∈ Set.Ioc (-Real.sqrt (k + 1 : ℕ) / 2) (Real.sqrt (k + 1 : ℕ) / 2)
          · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ u) hv)]
          · rw [Set.indicator_of_notMem hv,
              Set.indicator_of_notMem (fun h => hv h.2)]
        rw [heq]
        exact hcont.measurable.indicator hset
      exact hmeas.stronglyMeasurable.integral_prod_right'.measurable
    · have hint : Integrable (fun u : ℝ => Real.exp (-(1 / 6 : ℝ) * u ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by norm_num)
      convert hint.const_mul C using 1
      ext u; congr 2; ring
    · intro k
      filter_upwards with u
      simp only [H]
      by_cases hu : u ∈ Set.Ioc (-Real.sqrt (k + 1 : ℕ) / 2) (Real.sqrt (k + 1 : ℕ) / 2)
      · rw [Set.indicator_of_mem hu]
        have hint : Integrable (fun v : ℝ => Real.exp (-u ^ 2 / 6) * Real.exp (-v ^ 2 / 18)) volume := by
          have h1 : Integrable (fun v : ℝ => Real.exp (-(1 / 18 : ℝ) * v ^ 2)) volume :=
            integrable_exp_neg_mul_sq (by norm_num)
          convert h1.const_mul (Real.exp (-u ^ 2 / 6)) using 1
          ext v; congr 2; ring
        calc ‖∫ v : ℝ, f (k + 1) u v‖
            ≤ ∫ v : ℝ, ‖f (k + 1) u v‖ := MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ v : ℝ, Real.exp (-u ^ 2 / 6) * Real.exp (-v ^ 2 / 18) := by
              refine MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint ?_
              exact ae_of_all _ fun v => hbound (k + 1) (by omega) u v hu
          _ = C * Real.exp (-u ^ 2 / 6) := by
              rw [MeasureTheory.integral_const_mul, mul_comm]
      · rw [Set.indicator_of_notMem hu, norm_zero]
        have hC : 0 ≤ C := MeasureTheory.integral_nonneg fun _ => Real.exp_nonneg _
        positivity
    · filter_upwards with u
      exact (hH_tendsto u).comp (tendsto_add_atTop_nat 1)
  have hval : (∫ u : ℝ, ∫ v : ℝ, Real.exp (-u ^ 2 / 4 - v ^ 2 / 12)) = 4 * Real.sqrt 3 * Real.pi := by
    have hsplit : ∀ u : ℝ,
        (∫ v : ℝ, Real.exp (-u ^ 2 / 4 - v ^ 2 / 12)) =
          Real.exp (-(1 / 4 : ℝ) * u ^ 2) * ∫ v : ℝ, Real.exp (-(1 / 12 : ℝ) * v ^ 2) := by
      intro u
      have : ∀ v : ℝ, Real.exp (-u ^ 2 / 4 - v ^ 2 / 12) =
          Real.exp (-(1 / 4 : ℝ) * u ^ 2) * Real.exp (-(1 / 12 : ℝ) * v ^ 2) := by
        intro v
        rw [← Real.exp_add]; congr 1; ring
      simp_rw [this, MeasureTheory.integral_const_mul]
    simp_rw [hsplit, MeasureTheory.integral_mul_const]
    rw [integral_gaussian (1 / 4 : ℝ), integral_gaussian (1 / 12 : ℝ)]
    have h1 : Real.pi / (1 / 4 : ℝ) = 4 * Real.pi := by ring
    have h2 : Real.pi / (1 / 12 : ℝ) = 12 * Real.pi := by ring
    rw [h1, h2]
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
    have h3 : (4 * Real.pi) * (12 * Real.pi) = (4 * Real.pi) ^ 2 * 3 := by ring
    rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
    ring
  rwa [hval] at h_outer_tendsto

/-! ### Step 4: Exponential Decay Outside the Central Box -/

private lemma abs_P_le_exp_neg_sum_sin_sq (n : ℕ) (θ φ : ℝ) :
    |P n θ φ| ≤ Real.exp (-(3 / 16 : ℝ) * ∑ k ∈ Finset.Icc 1 n, (Real.sin ((k : ℝ) * φ)) ^ 2) := by
  have hsq : ∀ k ∈ Finset.Icc 1 n,
      ((Real.cos θ + Real.cos ((k : ℝ) * φ)) / 2) ^ 2 ≤
        Real.exp (-(3 / 8 : ℝ) * (Real.sin ((k : ℝ) * φ)) ^ 2) := by
    intro k _
    set α := (k : ℝ) * φ
    set c := |Real.cos α|
    have hc0 : 0 ≤ c := abs_nonneg _
    have hc1 : c ≤ 1 := Real.abs_cos_le_one α
    have h1 : |(Real.cos θ + Real.cos α) / 2| ≤ (1 + c) / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := abs_add_le (Real.cos θ) (Real.cos α)
      linarith [Real.abs_cos_le_one θ]
    have h2 : ((Real.cos θ + Real.cos α) / 2) ^ 2 ≤ ((1 + c) / 2) ^ 2 := by
      nlinarith [abs_le.mp h1]
    have h3 : ((1 + c) / 2) ^ 2 ≤ 1 - (3 / 8 : ℝ) * (1 - c ^ 2) := by
      nlinarith
    have h4 : 1 - c ^ 2 = (Real.sin α) ^ 2 := by
      simp only [c, sq_abs]
      linarith [Real.sin_sq_add_cos_sq α]
    rw [h4] at h3
    have h5 : 1 - (3 / 8 : ℝ) * (Real.sin α) ^ 2 ≤ Real.exp (-(3 / 8 : ℝ) * (Real.sin α) ^ 2) := by
      linarith [Real.add_one_le_exp (-(3 / 8 : ℝ) * (Real.sin α) ^ 2)]
    exact le_trans h2 (le_trans h3 h5)
  have hprod : (P n θ φ) ^ 2 ≤
      Real.exp (-(3 / 8 : ℝ) * ∑ k ∈ Finset.Icc 1 n, (Real.sin ((k : ℝ) * φ)) ^ 2) := by
    unfold P
    rw [← Finset.prod_pow]
    calc ∏ k ∈ Finset.Icc 1 n, ((Real.cos θ + Real.cos ((k : ℝ) * φ)) / 2) ^ 2
        ≤ ∏ k ∈ Finset.Icc 1 n, Real.exp (-(3 / 8 : ℝ) * (Real.sin ((k : ℝ) * φ)) ^ 2) :=
          Finset.prod_le_prod (fun _ _ => sq_nonneg _) hsq
      _ = Real.exp (∑ k ∈ Finset.Icc 1 n, (-(3 / 8 : ℝ) * (Real.sin ((k : ℝ) * φ)) ^ 2)) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (-(3 / 8 : ℝ) * ∑ k ∈ Finset.Icc 1 n, (Real.sin ((k : ℝ) * φ)) ^ 2) := by
          rw [← Finset.mul_sum]
  have hsq_exp : (Real.exp (-(3 / 16 : ℝ) * ∑ k ∈ Finset.Icc 1 n, (Real.sin ((k : ℝ) * φ)) ^ 2)) ^ 2 =
      Real.exp (-(3 / 8 : ℝ) * ∑ k ∈ Finset.Icc 1 n, (Real.sin ((k : ℝ) * φ)) ^ 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [← hsq_exp] at hprod
  have := sq_le_sq.mp hprod
  rwa [abs_of_pos (Real.exp_pos _)] at this

private lemma sum_cos_two_mul_bound (n : ℕ) (φ : ℝ) :
    |2 * Real.sin φ * ∑ k ∈ Finset.Icc 1 n, Real.cos (2 * (k : ℝ) * φ)| ≤ 2 := by
  have htel : 2 * Real.sin φ * ∑ k ∈ Finset.Icc 1 n, Real.cos (2 * (k : ℝ) * φ) =
      Real.sin ((2 * (n : ℝ) + 1) * φ) - Real.sin φ := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), mul_add, ih]
      have htrig : 2 * Real.sin φ * Real.cos (2 * ((m + 1 : ℕ) : ℝ) * φ) =
          Real.sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * φ) - Real.sin ((2 * (m : ℝ) + 1) * φ) := by
        have h1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) * φ = 2 * ((m + 1 : ℕ) : ℝ) * φ + φ := by
          push_cast; ring
        have h2 : (2 * (m : ℝ) + 1) * φ = 2 * ((m + 1 : ℕ) : ℝ) * φ - φ := by
          push_cast; ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
      linarith
  rw [htel]
  calc |Real.sin ((2 * (n : ℝ) + 1) * φ) - Real.sin φ|
      ≤ |Real.sin ((2 * (n : ℝ) + 1) * φ)| + |Real.sin φ| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

private lemma abs_sin_eq_sin_abs_of_le_pi {x : ℝ} (hx : |x| ≤ Real.pi) :
    |Real.sin x| = Real.sin |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by rwa [abs_of_nonneg h] at hx))]
  · rw [abs_of_nonpos h]
    have hnn : 0 ≤ Real.sin (-x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) (by rwa [abs_of_nonpos h] at hx)
    rw [Real.sin_neg] at hnn ⊢
    rw [abs_of_nonpos (by linarith)]

private lemma abs_P_tail_bound {n : ℕ} (hn : 32 ≤ n) {θ φ : ℝ}
    (hθpi : |θ| ≤ Real.pi) (hφpi : |φ| ≤ Real.pi)
    (hout : ¬ (|θ| ≤ 1 / 2 ∧ |φ| ≤ 1 / (2 * (n : ℝ)))) :
    |P n θ φ| ≤ Real.exp (-(n : ℝ) / 100000) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  by_cases hφ1 : |φ| ≤ 1 / (2 * (n : ℝ))
  · -- Case 1: |φ| ≤ 1 / (2 * n) and |θ| > 1/2
    have hθ_gt : 1 / 2 < |θ| := by
      by_contra h
      exact hout ⟨not_lt.mp h, hφ1⟩
    have hcosθ : Real.cos θ ≤ 11 / 12 := by
      have h1 : Real.cos |θ| ≤ Real.cos (1 / 2) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
          ⟨abs_nonneg θ, hθpi⟩ hθ_gt.le
      rw [Real.cos_abs] at h1
      have h2 := cos_le_one_sub_sq_div_three (t := 1 / 2) (by norm_num)
      linarith
    have hfac : ∀ k ∈ Finset.Icc 1 n,
        |(Real.cos θ + Real.cos ((k : ℝ) * φ)) / 2| ≤ 23 / 24 := by
      intro k hk
      have hk_le : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hkφ : |(k : ℝ) * φ| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        calc (k : ℝ) * |φ| ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) :=
              mul_le_mul hk_le hφ1 (abs_nonneg φ) hn_pos.le
          _ = 1 / 2 := by field_simp [hn_pos.ne']
      have hcosk : 7 / 8 ≤ Real.cos ((k : ℝ) * φ) := by
        have hsq : ((k : ℝ) * φ) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hkφ]
        linarith [Real.one_sub_sq_div_two_le_cos (x := (k : ℝ) * φ)]
      rw [abs_le]
      constructor
      · linarith [Real.neg_one_le_cos θ]
      · linarith [Real.cos_le_one ((k : ℝ) * φ)]
    unfold P
    rw [Finset.abs_prod]
    calc ∏ k ∈ Finset.Icc 1 n, |(Real.cos θ + Real.cos ((k : ℝ) * φ)) / 2|
        ≤ ∏ _k ∈ Finset.Icc 1 n, (23 / 24 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) hfac
      _ = (23 / 24 : ℝ) ^ n := by rw [Finset.prod_const, Nat.card_Icc, add_tsub_cancel_right]
      _ ≤ (Real.exp (-1 / 24)) ^ n := by
          gcongr
          linarith [Real.add_one_le_exp (-1 / 24 : ℝ)]
      _ = Real.exp (-(n : ℝ) / 24) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(n : ℝ) / 100000) := by
          apply Real.exp_le_exp.mpr; linarith
  · push Not at hφ1
    by_cases hφ2 : |φ| ≤ 4 / (n : ℝ)
    · -- Subcase 2a: 1 / (2 * n) < |φ| ≤ 4 / n
      refine le_trans (abs_P_le_exp_neg_sum_sin_sq n θ φ) ?_
      apply Real.exp_le_exp.mpr
      have hsub : Finset.Icc (n / 8 + 1) (n / 4) ⊆ Finset.Icc 1 n := by
        intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      have hsum_ge : ((Finset.Icc (n / 8 + 1) (n / 4)).card : ℝ) * (1 / 1024 : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 n, (Real.sin ((k : ℝ) * φ)) ^ 2 := by
        calc ((Finset.Icc (n / 8 + 1) (n / 4)).card : ℝ) * (1 / 1024 : ℝ)
            = ∑ _k ∈ Finset.Icc (n / 8 + 1) (n / 4), (1 / 1024 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.Icc (n / 8 + 1) (n / 4), (Real.sin ((k : ℝ) * φ)) ^ 2 := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk1 : (n : ℝ) / 8 < (k : ℝ) := by
                have : n / 8 + 1 ≤ k := (Finset.mem_Icc.mp hk).1
                have hdiv : (n : ℝ) < 8 * ((n / 8 : ℕ) : ℝ) + 8 := by exact_mod_cast (by omega : n < 8 * (n / 8) + 8)
                have hk' : ((n / 8 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
                linarith
              have hk2 : (k : ℝ) ≤ (n : ℝ) / 4 := by
                have : k ≤ n / 4 := (Finset.mem_Icc.mp hk).2
                have hdiv : 4 * ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * (n / 4) ≤ n)
                have hk' : (k : ℝ) ≤ ((n / 4 : ℕ) : ℝ) := by exact_mod_cast this
                linarith
              have hlo : 1 / 16 ≤ |(k : ℝ) * φ| := by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
                have := mul_le_mul hk1.le hφ1.le (by positivity) (by positivity)
                have hcalc : (n : ℝ) / 8 * (1 / (2 * (n : ℝ))) = 1 / 16 := by field_simp [hn_pos.ne']; norm_num
                linarith
              have hhi : |(k : ℝ) * φ| ≤ 1 := by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
                have := mul_le_mul hk2 hφ2 (abs_nonneg φ) (by positivity)
                have hcalc : (n : ℝ) / 4 * (4 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
                linarith
              have hsin : 1 / 32 ≤ |Real.sin ((k : ℝ) * φ)| := by
                have h1 := half_le_sin_of_Icc (abs_nonneg ((k : ℝ) * φ)) hhi
                have h2 := abs_sin_eq_sin_abs_of_le_pi (le_trans hhi (by linarith [Real.pi_gt_three]))
                linarith
              nlinarith [sq_abs (Real.sin ((k : ℝ) * φ))]
          _ ≤ ∑ k ∈ Finset.Icc 1 n, (Real.sin ((k : ℝ) * φ)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      have hcard : (n : ℝ) / 16 ≤ ((Finset.Icc (n / 8 + 1) (n / 4)).card : ℝ) := by
        rw [Nat.card_Icc]
        have : n ≤ 16 * (n / 4 + 1 - (n / 8 + 1)) := by omega
        have hcast : (n : ℝ) ≤ 16 * ((n / 4 + 1 - (n / 8 + 1) : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    · push Not at hφ2
      by_cases hφ3 : |φ| < Real.pi - 4 / (n : ℝ)
      · -- Subcase 2b: 4 / n < |φ| < π - 4 / n
        refine le_trans (abs_P_le_exp_neg_sum_sin_sq n θ φ) ?_
        apply Real.exp_le_exp.mpr
        have hsin_lb : 2 / (n : ℝ) ≤ |Real.sin φ| := by
          set t := min |φ| (Real.pi - |φ|)
          have ht_gt : 4 / (n : ℝ) < t := lt_min hφ2 (by linarith)
          have ht_le_pi2 : t ≤ Real.pi / 2 := by
            by_cases h : |φ| ≤ Real.pi / 2
            · exact le_trans (min_le_left _ _) h
            · exact le_trans (min_le_right _ _) (by linarith)
          have hsin_eq : |Real.sin φ| = Real.sin t := by
            rw [abs_sin_eq_sin_abs_of_le_pi hφpi]
            by_cases h : |φ| ≤ Real.pi - |φ|
            · simp [t, min_eq_left h]
            · simp [t, min_eq_right (le_of_not_ge h), Real.sin_pi_sub]
          rw [hsin_eq]
          set s := min t 1
          have hs0 : 0 ≤ s := le_min (by linarith [show (0 : ℝ) < 4 / n by positivity]) (by norm_num)
          have hs1 : s ≤ 1 := min_le_right _ _
          have hs_le_t : s ≤ t := min_le_left _ _
          have hmono : Real.sin s ≤ Real.sin t :=
            Real.strictMonoOn_sin.monotoneOn
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
              ⟨by linarith [Real.pi_pos], ht_le_pi2⟩ hs_le_t
          have hs_lb : 4 / (n : ℝ) ≤ s := by
            refine le_min ht_gt.le ?_
            rw [div_le_one hn_pos]
            exact_mod_cast (by omega : 4 ≤ n)
          have hhalf := half_le_sin_of_Icc hs0 hs1
          have hdiv2 : (4 / (n : ℝ)) / 2 = 2 / (n : ℝ) := by ring
          linarith
        have hcos_sum : |∑ k ∈ Finset.Icc 1 n, Real.cos (2 * (k : ℝ) * φ)| ≤ (n : ℝ) / 2 := by
          have htel := sum_cos_two_mul_bound n φ
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htel
          have hsin_pos : 0 < |Real.sin φ| := lt_of_lt_of_le (by positivity) hsin_lb
          have h1 : |∑ k ∈ Finset.Icc 1 n, Real.cos (2 * (k : ℝ) * φ)| ≤ 1 / |Real.sin φ| := by
            rw [le_div_iff₀ hsin_pos]
            linarith
          have h2 : 1 / |Real.sin φ| ≤ (n : ℝ) / 2 := by
            rw [div_le_iff₀ hsin_pos]
            have := mul_le_mul_of_nonneg_left hsin_lb (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
            have hcalc : (n : ℝ) / 2 * (2 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
            linarith
          exact le_trans h1 h2
        have hsin_sum : (n : ℝ) / 4 ≤ ∑ k ∈ Finset.Icc 1 n, (Real.sin ((k : ℝ) * φ)) ^ 2 := by
          have hid : 2 * ∑ k ∈ Finset.Icc 1 n, (Real.sin ((k : ℝ) * φ)) ^ 2 =
              (n : ℝ) - ∑ k ∈ Finset.Icc 1 n, Real.cos (2 * (k : ℝ) * φ) := by
            rw [Finset.mul_sum]
            have hterm : ∀ k ∈ Finset.Icc 1 n,
                2 * (Real.sin ((k : ℝ) * φ)) ^ 2 = 1 - Real.cos (2 * (k : ℝ) * φ) := by
              intro k _
              have := Real.cos_two_mul ((k : ℝ) * φ)
              have hsc := Real.sin_sq_add_cos_sq ((k : ℝ) * φ)
              have hmul : 2 * ((k : ℝ) * φ) = 2 * (k : ℝ) * φ := by ring
              rw [hmul] at this
              linarith
            rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
              Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
          linarith [(abs_le.mp hcos_sum).2]
        linarith
      · -- Subcase 2c: π - 4 / n ≤ |φ| ≤ π
        push Not at hφ3
        set ψ := Real.pi - |φ|
        have hψ0 : 0 ≤ ψ := by linarith
        have hψ4 : ψ ≤ 4 / (n : ℝ) := by linarith
        have hcos_alt : ∀ k : ℕ, Real.cos ((k : ℝ) * φ) = (-1 : ℝ) ^ k * Real.cos ((k : ℝ) * ψ) := by
          intro k
          have h1 : Real.cos ((k : ℝ) * φ) = Real.cos ((k : ℝ) * |φ|) := by
            rcases le_total 0 φ with h | h
            · rw [abs_of_nonneg h]
            · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
          rw [h1, show (k : ℝ) * |φ| = (k : ℝ) * Real.pi - (k : ℝ) * ψ by simp [ψ]; ring]
          rw [Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero]
        have hpair : ∀ j ∈ Finset.Icc 1 (n / 2),
            |((Real.cos θ + Real.cos (((2 * j - 1 : ℕ) : ℝ) * φ)) / 2) *
             ((Real.cos θ + Real.cos (((2 * j : ℕ) : ℝ) * φ)) / 2)| ≤ 1 / 2 := by
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [hcos_alt (2 * j - 1), hcos_alt (2 * j)]
          have hodd : (-1 : ℝ) ^ (2 * j - 1) = -1 := by
            rw [show 2 * j - 1 = 2 * (j - 1) + 1 by omega, pow_succ, pow_mul]
            norm_num
          have heven : (-1 : ℝ) ^ (2 * j) = 1 := by
            rw [pow_mul]; norm_num
          rw [hodd, heven, neg_one_mul, one_mul]
          set d := Real.cos (((2 * j - 1 : ℕ) : ℝ) * ψ)
          set c := Real.cos (((2 * j : ℕ) : ℝ) * ψ)
          have hdc : |c - d| ≤ 4 / (n : ℝ) := by
            have hlip := Real.abs_cos_sub_cos_le (((2 * j : ℕ) : ℝ) * ψ) (((2 * j - 1 : ℕ) : ℝ) * ψ)
            have hsub : ((2 * j : ℕ) : ℝ) * ψ - ((2 * j - 1 : ℕ) : ℝ) * ψ = ψ := by
              have : ((2 * j : ℕ) : ℝ) = ((2 * j - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : 2 * j = 2 * j - 1 + 1)
              nlinarith
            rw [hsub, abs_of_nonneg hψ0] at hlip
            exact le_trans hlip hψ4
          have hsplit : (Real.cos θ + -d) * (Real.cos θ + c) =
              ((Real.cos θ) ^ 2 - c ^ 2) + (c - d) * (Real.cos θ + c) := by ring
          have hbound1 : |(Real.cos θ) ^ 2 - c ^ 2| ≤ 1 := by
            have h1 : 0 ≤ (Real.cos θ) ^ 2 := sq_nonneg _
            have h2 : (Real.cos θ) ^ 2 ≤ 1 := by nlinarith [Real.abs_cos_le_one θ, abs_le.mp (Real.abs_cos_le_one θ)]
            have h3 : 0 ≤ c ^ 2 := sq_nonneg _
            have h4 : c ^ 2 ≤ 1 := by nlinarith [Real.abs_cos_le_one (((2 * j : ℕ) : ℝ) * ψ), abs_le.mp (Real.abs_cos_le_one (((2 * j : ℕ) : ℝ) * ψ))]
            rw [abs_le]; constructor <;> linarith
          have hbound2 : |Real.cos θ + c| ≤ 2 := by
            calc |Real.cos θ + c| ≤ |Real.cos θ| + |c| := abs_add_le _ _
              _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
              _ = 2 := by norm_num
          have h4n : 4 / (n : ℝ) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ hn_pos (by norm_num)]
            have : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          calc |((Real.cos θ + -d) / 2) * ((Real.cos θ + c) / 2)|
              = |(Real.cos θ + -d) * (Real.cos θ + c)| / 4 := by
                rw [show ((Real.cos θ + -d) / 2) * ((Real.cos θ + c) / 2) =
                  ((Real.cos θ + -d) * (Real.cos θ + c)) / 4 by ring, abs_div,
                  abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            _ ≤ (|(Real.cos θ) ^ 2 - c ^ 2| + |c - d| * |Real.cos θ + c|) / 4 := by
                rw [hsplit]
                gcongr
                exact le_trans (abs_add_le _ _) (by rw [abs_mul])
            _ ≤ (1 + (1 / 8) * 2) / 4 := by
                gcongr
                exact le_trans hdc h4n
            _ ≤ 1 / 2 := by norm_num
        -- Pair up 1..(2*(n/2)) and bound any remaining factor by 1
        have hP_le : |P n θ φ| ≤ (1 / 2 : ℝ) ^ (n / 2) := by
          unfold P
          rw [Finset.abs_prod]
          have hsub : Finset.Icc 1 (2 * (n / 2)) ⊆ Finset.Icc 1 n := by
            intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
          have h1 : ∏ k ∈ Finset.Icc 1 n, |(Real.cos θ + Real.cos ((k : ℝ) * φ)) / 2| ≤
              ∏ k ∈ Finset.Icc 1 (2 * (n / 2)), |(Real.cos θ + Real.cos ((k : ℝ) * φ)) / 2| := by
            rw [← Finset.prod_sdiff hsub]
            refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) ?_
            refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun k _ => ?_
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            calc |Real.cos θ + Real.cos ((k : ℝ) * φ)| / 2
                ≤ (|Real.cos θ| + |Real.cos ((k : ℝ) * φ)|) / 2 := by gcongr; exact abs_add_le _ _
              _ ≤ (1 + 1) / 2 := by gcongr <;> exact Real.abs_cos_le_one _
              _ = 1 := by norm_num
          have h2 : ∏ k ∈ Finset.Icc 1 (2 * (n / 2)), |(Real.cos θ + Real.cos ((k : ℝ) * φ)) / 2| =
              ∏ j ∈ Finset.Icc 1 (n / 2),
                |((Real.cos θ + Real.cos (((2 * j - 1 : ℕ) : ℝ) * φ)) / 2) *
                 ((Real.cos θ + Real.cos (((2 * j : ℕ) : ℝ) * φ)) / 2)| := by
            clear h1 hsub hpair
            induction (n / 2) with
            | zero => simp
            | succ m ih =>
              rw [show Finset.Icc 1 (2 * (m + 1)) =
                  insert (2 * m + 2) (insert (2 * m + 1) (Finset.Icc 1 (2 * m))) by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
              rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), ih]
              rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
              rw [Finset.prod_insert (by simp)]
              rw [abs_mul, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
                show 2 * (m + 1) = 2 * m + 2 by omega]
              ring
          refine le_trans h1 ?_
          rw [h2]
          calc ∏ j ∈ Finset.Icc 1 (n / 2),
                  |((Real.cos θ + Real.cos (((2 * j - 1 : ℕ) : ℝ) * φ)) / 2) *
                   ((Real.cos θ + Real.cos (((2 * j : ℕ) : ℝ) * φ)) / 2)|
              ≤ ∏ _j ∈ Finset.Icc 1 (n / 2), (1 / 2 : ℝ) :=
                Finset.prod_le_prod (fun _ _ => abs_nonneg _) hpair
            _ = (1 / 2 : ℝ) ^ (n / 2) := by
                rw [Finset.prod_const, Nat.card_Icc, add_tsub_cancel_right]
        refine le_trans hP_le ?_
        calc (1 / 2 : ℝ) ^ (n / 2)
            ≤ (Real.exp (-1 / 2)) ^ (n / 2) := by
              gcongr
              linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
          _ = Real.exp (-((n / 2 : ℕ) : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(n : ℝ) / 100000) := by
              apply Real.exp_le_exp.mpr
              have : n ≤ 3 * (n / 2) := by omega
              have hcast : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
              linarith

/-! ### Step 5: Combining Central Box and Tail to Conclude Asymptotic Equivalence -/

private lemma abs_integral_Ioo_le {a b C : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo a b, |f x| ≤ C) :
    |∫ x in a..b, f x| ≤ C * (b - a) := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  calc |∫ x in Set.Ioo a b, f x|
      = ‖∫ x in Set.Ioo a b, f x‖ := (Real.norm_eq_abs _).symm
    _ ≤ C * (volume (Set.Ioo a b)).toReal := by
        apply MeasureTheory.norm_setIntegral_le_of_norm_le_const (by simp)
        intro x hx
        rw [Real.norm_eq_abs]
        exact hf x hx
    _ = C * (b - a) := by
        rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma tail_integral_bound {n : ℕ} (hn : 32 ≤ n) :
    |(∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, P n θ φ) -
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2),
        ∫ φ in (-1 / (2 * (n : ℝ)))..(1 / (2 * (n : ℝ))), P n θ φ)| ≤
      4 * Real.pi ^ 2 * Real.exp (-(n : ℝ) / 100000) := by
  set C := Real.exp (-(n : ℝ) / 100000)
  have hC : 0 ≤ C := Real.exp_nonneg _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hε : 1 / (2 * (n : ℝ)) ≤ Real.pi := by
    have : 1 / (2 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)]
    linarith [Real.pi_gt_three]
  have h12 : (1 / 2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hcont : ∀ θ : ℝ, Continuous (fun φ => P n θ φ) := fun θ => by unfold P; fun_prop
  have hcont_outer : Continuous (fun θ => ∫ φ in (-Real.pi)..Real.pi, P n θ φ) := by
    have hP : Continuous (Function.uncurry (P n)) := by unfold P; fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hP (-Real.pi) Real.pi
  -- Split outer integral [-π, π] into [-π, -1/2], [-1/2, 1/2], [1/2, π]
  have hsplit_out :
      (∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, P n θ φ) =
      (∫ θ in (-Real.pi)..(-1 / 2 : ℝ), ∫ φ in (-Real.pi)..Real.pi, P n θ φ) +
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2), ∫ φ in (-Real.pi)..Real.pi, P n θ φ) +
      (∫ θ in (1 / 2 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, P n θ φ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_outer.intervalIntegrable (μ := volume) (-Real.pi) (-1 / 2))
      (hcont_outer.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_outer.intervalIntegrable (μ := volume) (-Real.pi) (1 / 2))
      (hcont_outer.intervalIntegrable (μ := volume) (1 / 2) Real.pi)
    linarith
  -- Split middle integral over φ into [-π, -1/(2n)], [-1/(2n), 1/(2n)], [1/(2n), π]
  have hsplit_mid : ∀ θ : ℝ,
      (∫ φ in (-Real.pi)..Real.pi, P n θ φ) -
        (∫ φ in (-1 / (2 * (n : ℝ)))..(1 / (2 * (n : ℝ))), P n θ φ) =
      (∫ φ in (-Real.pi)..(-1 / (2 * (n : ℝ))), P n θ φ) +
      (∫ φ in (1 / (2 * (n : ℝ)))..Real.pi, P n θ φ) := by
    intro θ
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont θ).intervalIntegrable (μ := volume) (-Real.pi) (-1 / (2 * (n : ℝ))))
      ((hcont θ).intervalIntegrable (μ := volume) (-1 / (2 * (n : ℝ))) (1 / (2 * (n : ℝ))))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont θ).intervalIntegrable (μ := volume) (-Real.pi) (1 / (2 * (n : ℝ))))
      ((hcont θ).intervalIntegrable (μ := volume) (1 / (2 * (n : ℝ))) Real.pi)
    linarith
  have hcont_mid : Continuous (fun θ => ∫ φ in (-1 / (2 * (n : ℝ)))..(1 / (2 * (n : ℝ))), P n θ φ) := by
    have hP : Continuous (Function.uncurry (P n)) := by unfold P; fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hP _ _
  have hdiff :
      (∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, P n θ φ) -
        (∫ θ in (-1 / 2 : ℝ)..(1 / 2),
          ∫ φ in (-1 / (2 * (n : ℝ)))..(1 / (2 * (n : ℝ))), P n θ φ) =
      (∫ θ in (-Real.pi)..(-1 / 2 : ℝ), ∫ φ in (-Real.pi)..Real.pi, P n θ φ) +
      (∫ θ in (1 / 2 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, P n θ φ) +
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2),
        ((∫ φ in (-Real.pi)..(-1 / (2 * (n : ℝ))), P n θ φ) +
         (∫ φ in (1 / (2 * (n : ℝ)))..Real.pi, P n θ φ))) := by
    rw [hsplit_out]
    have hsub := intervalIntegral.integral_sub
      (hcont_outer.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2))
      (hcont_mid.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2))
    simp_rw [hsplit_mid] at hsub
    linarith
  rw [hdiff]
  have hb1 : |∫ θ in (-Real.pi)..(-1 / 2 : ℝ), ∫ φ in (-Real.pi)..Real.pi, P n θ φ| ≤
      (C * (2 * Real.pi)) * (Real.pi - 1 / 2) := by
    have := abs_integral_Ioo_le (a := -Real.pi) (b := -1 / 2) (C := C * (2 * Real.pi))
      (by linarith) (f := fun θ => ∫ φ in (-Real.pi)..Real.pi, P n θ φ) fun θ hθ => by
        have hθ_abs : 1 / 2 < |θ| := by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2]
        have hθ_pi : |θ| ≤ Real.pi := by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.1]
        have h1 := abs_integral_Ioo_le (a := -Real.pi) (b := Real.pi) (C := C)
          (by linarith) (f := fun φ => P n θ φ) fun φ hφ => by
            apply abs_P_tail_bound hn hθ_pi (abs_le.mpr ⟨hφ.1.le, hφ.2.le⟩)
            intro h; linarith [h.1]
        linarith
    linarith
  have hb2 : |∫ θ in (1 / 2 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, P n θ φ| ≤
      (C * (2 * Real.pi)) * (Real.pi - 1 / 2) := by
    have := abs_integral_Ioo_le (a := 1 / 2) (b := Real.pi) (C := C * (2 * Real.pi))
      (by linarith) (f := fun θ => ∫ φ in (-Real.pi)..Real.pi, P n θ φ) fun θ hθ => by
        have hθ_abs : 1 / 2 < |θ| := by rw [abs_of_pos (by linarith [hθ.1])]; linarith [hθ.1]
        have hθ_pi : |θ| ≤ Real.pi := by rw [abs_of_pos (by linarith [hθ.1])]; linarith [hθ.2]
        have h1 := abs_integral_Ioo_le (a := -Real.pi) (b := Real.pi) (C := C)
          (by linarith) (f := fun φ => P n θ φ) fun φ hφ => by
            apply abs_P_tail_bound hn hθ_pi (abs_le.mpr ⟨hφ.1.le, hφ.2.le⟩)
            intro h; linarith [h.1]
        linarith
    linarith
  have hb3 : |∫ θ in (-1 / 2 : ℝ)..(1 / 2),
      ((∫ φ in (-Real.pi)..(-1 / (2 * (n : ℝ))), P n θ φ) +
       (∫ φ in (1 / (2 * (n : ℝ)))..Real.pi, P n θ φ))| ≤
      (C * (2 * Real.pi)) * 1 := by
    have hneg_eps : -1 / (2 * (n : ℝ)) = -(1 / (2 * (n : ℝ))) := neg_div (2 * (n : ℝ)) 1
    have hpos_eps : 0 < 1 / (2 * (n : ℝ)) := by positivity
    have := abs_integral_Ioo_le (a := -1 / 2) (b := 1 / 2) (C := C * (2 * Real.pi))
      (by norm_num)
      (f := fun θ => (∫ φ in (-Real.pi)..(-1 / (2 * (n : ℝ))), P n θ φ) +
                     (∫ φ in (1 / (2 * (n : ℝ)))..Real.pi, P n θ φ)) fun θ hθ => by
        have hθ_pi : |θ| ≤ Real.pi := by
          rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, Real.pi_gt_three]
        have hl := abs_integral_Ioo_le (a := -Real.pi) (b := -1 / (2 * (n : ℝ))) (C := C)
          (by linarith) (f := fun φ => P n θ φ) fun φ hφ => by
            have hφ_neg : φ < 0 := by linarith [hφ.2]
            have hφ_gt : 1 / (2 * (n : ℝ)) < |φ| := by rw [abs_of_neg hφ_neg]; linarith [hφ.2]
            have hφ_pi : |φ| ≤ Real.pi := by rw [abs_of_neg hφ_neg]; linarith [hφ.1]
            apply abs_P_tail_bound hn hθ_pi hφ_pi
            intro h; linarith [h.2]
        have hr := abs_integral_Ioo_le (a := 1 / (2 * (n : ℝ))) (b := Real.pi) (C := C)
          (by linarith) (f := fun φ => P n θ φ) fun φ hφ => by
            have hφ_pos : 0 < φ := lt_trans hpos_eps hφ.1
            have hφ_gt : 1 / (2 * (n : ℝ)) < |φ| := by rw [abs_of_pos hφ_pos]; linarith [hφ.1]
            have hφ_pi : |φ| ≤ Real.pi := by rw [abs_of_pos hφ_pos]; linarith [hφ.2]
            apply abs_P_tail_bound hn hθ_pi hφ_pi
            intro h; linarith [h.2]
        have hadd := abs_add_le
          (∫ φ in (-Real.pi)..(-1 / (2 * (n : ℝ))), P n θ φ)
          (∫ φ in (1 / (2 * (n : ℝ)))..Real.pi, P n θ φ)
        nlinarith
    linarith
  calc |(∫ θ in (-Real.pi)..(-1 / 2 : ℝ), ∫ φ in (-Real.pi)..Real.pi, P n θ φ) +
        (∫ θ in (1 / 2 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, P n θ φ) +
        (∫ θ in (-1 / 2 : ℝ)..(1 / 2),
          ((∫ φ in (-Real.pi)..(-1 / (2 * (n : ℝ))), P n θ φ) +
           (∫ φ in (1 / (2 * (n : ℝ)))..Real.pi, P n θ φ)))|
      ≤ |(∫ θ in (-Real.pi)..(-1 / 2 : ℝ), ∫ φ in (-Real.pi)..Real.pi, P n θ φ) +
         (∫ θ in (1 / 2 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, P n θ φ)| +
        |∫ θ in (-1 / 2 : ℝ)..(1 / 2),
          ((∫ φ in (-Real.pi)..(-1 / (2 * (n : ℝ))), P n θ φ) +
           (∫ φ in (1 / (2 * (n : ℝ)))..Real.pi, P n θ φ))| := abs_add_le _ _
    _ ≤ |∫ θ in (-Real.pi)..(-1 / 2 : ℝ), ∫ φ in (-Real.pi)..Real.pi, P n θ φ| +
        |∫ θ in (1 / 2 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, P n θ φ| +
        |∫ θ in (-1 / 2 : ℝ)..(1 / 2),
          ((∫ φ in (-Real.pi)..(-1 / (2 * (n : ℝ))), P n θ φ) +
           (∫ φ in (1 / (2 * (n : ℝ)))..Real.pi, P n θ φ))| := by
        gcongr; exact abs_add_le _ _
    _ ≤ (C * (2 * Real.pi)) * (Real.pi - 1 / 2) +
        (C * (2 * Real.pi)) * (Real.pi - 1 / 2) +
        (C * (2 * Real.pi)) * 1 := by linarith
    _ = 4 * Real.pi ^ 2 * C := by ring

private lemma full_integral_tendsto :
    Tendsto (fun n : ℕ =>
      (n : ℝ) ^ 2 * ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, P n θ φ)
      atTop (nhds (4 * Real.sqrt 3 * Real.pi)) := by
  have htail_zero : Tendsto (fun n : ℕ =>
      (n : ℝ) ^ 2 * ((∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, P n θ φ) -
        (∫ θ in (-1 / 2 : ℝ)..(1 / 2),
          ∫ φ in (-1 / (2 * (n : ℝ)))..(1 / (2 * (n : ℝ))), P n θ φ)))
      atTop (nhds 0) := by
    have hupper : Tendsto (fun n : ℕ =>
        (4 * Real.pi ^ 2) * ((n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / 100000))) atTop (nhds 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 100000))
      have h2 : Tendsto (fun n : ℕ =>
          (4 * Real.pi ^ 2 * 100000 ^ 2) *
            (((n : ℝ) / 100000) ^ 2 * Real.exp (-((n : ℝ) / 100000)))) atTop (nhds 0) := by
        simpa using h1.const_mul (4 * Real.pi ^ 2 * 100000 ^ 2)
      refine h2.congr fun n => ?_
      rw [neg_div]
      ring
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [eventually_ge_atTop 32] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]
    have h := tail_integral_bound hn
    calc (n : ℝ) ^ 2 * |(∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, P n θ φ) -
          (∫ θ in (-1 / 2 : ℝ)..(1 / 2),
            ∫ φ in (-1 / (2 * (n : ℝ)))..(1 / (2 * (n : ℝ))), P n θ φ)|
        ≤ (n : ℝ) ^ 2 * (4 * Real.pi ^ 2 * Real.exp (-(n : ℝ) / 100000)) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = 4 * Real.pi ^ 2 * ((n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / 100000)) := by ring
  have hsum := central_box_tendsto.add htail_zero
  rw [add_zero] at hsum
  refine hsum.congr fun n => ?_
  ring

end OMA.P_oeis_a188115

/-- Solution to OEIS A188115: `a(n) ~ sqrt(3) * 4^n / (π * n^2)`. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a188115.main := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim : Filter.Tendsto (fun n : ℕ =>
        ((n : ℝ) ^ 2 * ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
          OMA.P_oeis_a188115.P n θ φ) / (4 * Real.sqrt 3 * Real.pi))
        Filter.atTop (nhds 1) := by
      have hne : (4 * Real.sqrt 3 * Real.pi : ℝ) ≠ 0 := by positivity
      simpa [div_self hne] using OMA.P_oeis_a188115.full_integral_tendsto.div_const (4 * Real.sqrt 3 * Real.pi)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    dsimp only [Pi.div_apply]
    rw [OMA.P_oeis_a188115.a_eq_integral n]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h4n_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hn_ne, h4n_ne, hpi_ne, hsqrt_ne]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
