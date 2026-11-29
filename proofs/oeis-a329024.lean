import OMAStatements.S_oeis_a329024

/-!
# Proof of OEIS A329024 Asymptotics

We prove that the number `a n` of `2 * n`-step closed walks in `ℤ × ℤ` using the 12 steps
`(±3, ±3), (±3, ±1), (±1, ±3)` satisfies `a n ~ 3 * 144 ^ n / (19 * Real.pi * n)` as `n → ∞`.

The proof proceeds in four steps:
1. Express `a n` as a 2D Fourier integral over `[-π, π]^2` of `(12 * f θ φ) ^ (2 * n)`.
2. Use `π`-periodicity of `(f θ φ) ^ (2 * n)` in each variable to reduce to `[-π / 2, π / 2]^2`.
3. Bound `|f|` strictly below `1` away from `(0, 0)` on `[-π / 2, π / 2]^2`, and establish
   quadratic bounds near `(0, 0)`.
4. Rescale by `1 / √n` on `[-δ, δ]^2` and apply dominated convergence to obtain the 2D Gaussian
   integral `3 * Real.pi / 19`.
-/

namespace OMA.A329024Proof

open OMA.S_oeis_a329024
open Filter MeasureTheory Set
open scoped Topology

/-- Normalized step-sum cosine polynomial. -/
noncomputable def f (θ φ : ℝ) : ℝ :=
  (Real.cos (3 * θ) * Real.cos (3 * φ) + Real.cos (3 * θ) * Real.cos φ +
    Real.cos θ * Real.cos (3 * φ)) / 3

private lemma continuous_f : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := by
  unfold f
  fun_prop

/-! ### Step 1: 2D Fourier integral representation -/

private lemma integral_exp_I_mul_int (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * θ) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte]
    rw [intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · simp only [hm, ↓reduceIte]
    have hne : Complex.I * (m : ℂ) ≠ 0 := by
      exact mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * θ) / (Complex.I * (m : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun θ : ℝ => Complex.I * (m : ℂ) * (θ : ℂ))
          (Complex.I * (m : ℂ) * 1) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (m : ℂ))
      have h2 := h1.cexp.div_const (Complex.I * (m : ℂ))
      simpa [mul_div_cancel_right₀ _ hne] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun θ : ℝ =>
        Complex.exp (Complex.I * (m : ℂ) * θ)).intervalIntegrable _ _)]
    have hperiod : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have h1 : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hperiod, sub_self]

private lemma complex_cos_eq_exp (z : ℂ) :
    Complex.cos z = (Complex.exp (Complex.I * z) + Complex.exp (-(Complex.I * z))) / 2 := by
  rw [Complex.cos]
  congr 1
  ring_nf

private lemma sum_steps_exp (θ φ : ℝ) :
    ∑ s ∈ steps, Complex.exp (Complex.I * ((s.1 : ℂ) * θ + (s.2 : ℂ) * φ)) =
      ((12 * f θ φ : ℝ) : ℂ) := by
  have h1 : ∑ s ∈ steps, Complex.exp (Complex.I * ((s.1 : ℂ) * θ + (s.2 : ℂ) * φ)) =
      Complex.exp (Complex.I * (3 * θ + 3 * φ)) +
      Complex.exp (Complex.I * (3 * θ + -3 * φ)) +
      Complex.exp (Complex.I * (-3 * θ + 3 * φ)) +
      Complex.exp (Complex.I * (-3 * θ + -3 * φ)) +
      Complex.exp (Complex.I * (3 * θ + 1 * φ)) +
      Complex.exp (Complex.I * (3 * θ + -1 * φ)) +
      Complex.exp (Complex.I * (-3 * θ + 1 * φ)) +
      Complex.exp (Complex.I * (-3 * θ + -1 * φ)) +
      Complex.exp (Complex.I * (1 * θ + 3 * φ)) +
      Complex.exp (Complex.I * (1 * θ + -3 * φ)) +
      Complex.exp (Complex.I * (-1 * θ + 3 * φ)) +
      Complex.exp (Complex.I * (-1 * θ + -3 * φ)) := by
    simp only [steps]
    repeat (rw [Finset.sum_insert (by decide)])
    rw [Finset.sum_singleton]
    push_cast
    ring
  rw [h1]
  unfold f
  push_cast
  rw [complex_cos_eq_exp (3 * θ), complex_cos_eq_exp (3 * φ),
      complex_cos_eq_exp θ, complex_cos_eq_exp φ]
  simp only [mul_add, Complex.exp_add]
  have h1a : Complex.I * (1 * (θ : ℂ)) = Complex.I * (θ : ℂ) := by ring
  have h1b : Complex.I * (1 * (φ : ℂ)) = Complex.I * (φ : ℂ) := by ring
  have hm3a : Complex.I * (-3 * (θ : ℂ)) = -(Complex.I * (3 * (θ : ℂ))) := by ring
  have hm3b : Complex.I * (-3 * (φ : ℂ)) = -(Complex.I * (3 * (φ : ℂ))) := by ring
  have hm1a : Complex.I * (-1 * (θ : ℂ)) = -(Complex.I * (θ : ℂ)) := by ring
  have hm1b : Complex.I * (-1 * (φ : ℂ)) = -(Complex.I * (φ : ℂ)) := by ring
  rw [h1a, h1b, hm3a, hm3b, hm1a, hm1b]
  ring

private lemma fourier_repr (n : ℕ) :
    (a n : ℝ) * (4 * Real.pi ^ 2) =
      (144 : ℝ) ^ n *
        ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, (f θ φ) ^ (2 * n) := by
  have hC : ((a n : ℂ) * (4 * Real.pi ^ 2 : ℂ)) =
      ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        ((12 * f θ φ : ℝ) : ℂ) ^ (2 * n) := by
    have hpow : ∀ θ φ : ℝ, ((12 * f θ φ : ℝ) : ℂ) ^ (2 * n) =
        ∑ w : Fin (2 * n) → steps,
          Complex.exp (Complex.I * ((∑ i, ((w i : steps) : ℤ × ℤ).1 : ℤ) : ℂ) * θ) *
          Complex.exp (Complex.I * ((∑ i, ((w i : steps) : ℤ × ℤ).2 : ℤ) : ℂ) * φ) := by
      intro θ φ
      rw [← sum_steps_exp θ φ]
      have hsub : ∑ s ∈ steps, Complex.exp (Complex.I * ((s.1 : ℂ) * θ + (s.2 : ℂ) * φ)) =
          ∑ s : steps, Complex.exp (Complex.I * ((s.1.1 : ℂ) * θ + (s.1.2 : ℂ) * φ)) := by
        exact (Finset.sum_attach steps _).symm
      rw [hsub, Fintype.sum_pow]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp_rw [hpow]
    have hinner : ∀ θ : ℝ,
        ∫ φ in (-Real.pi)..Real.pi,
          ∑ w : Fin (2 * n) → steps,
            Complex.exp (Complex.I * ((∑ i, ((w i : steps) : ℤ × ℤ).1 : ℤ) : ℂ) * θ) *
            Complex.exp (Complex.I * ((∑ i, ((w i : steps) : ℤ × ℤ).2 : ℤ) : ℂ) * φ) =
        ∑ w : Fin (2 * n) → steps,
          Complex.exp (Complex.I * ((∑ i, ((w i : steps) : ℤ × ℤ).1 : ℤ) : ℂ) * θ) *
            (if (∑ i, ((w i : steps) : ℤ × ℤ).2) = 0 then (2 * Real.pi : ℂ) else 0) := by
      intro θ
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun w _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_int]
      · intro w _
        exact (by fun_prop : Continuous fun φ : ℝ =>
          Complex.exp (Complex.I * ((∑ i, ((w i : steps) : ℤ × ℤ).1 : ℤ) : ℂ) * θ) *
          Complex.exp (Complex.I * ((∑ i, ((w i : steps) : ℤ × ℤ).2 : ℤ) : ℂ) * φ)).intervalIntegrable _ _
    simp_rw [hinner]
    rw [intervalIntegral.integral_finsetSum]
    · have hterm : ∀ w : Fin (2 * n) → steps,
          ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * ((∑ i, ((w i : steps) : ℤ × ℤ).1 : ℤ) : ℂ) * θ) *
              (if (∑ i, ((w i : steps) : ℤ × ℤ).2) = 0 then (2 * Real.pi : ℂ) else 0) =
          if ∑ i, ((w i : steps) : ℤ × ℤ) = 0 then (4 * Real.pi ^ 2 : ℂ) else 0 := by
        intro w
        rw [intervalIntegral.integral_mul_const, integral_exp_I_mul_int]
        have hpair : (∑ i, ((w i : steps) : ℤ × ℤ) = 0) ↔
            (∑ i, ((w i : steps) : ℤ × ℤ).1 = 0 ∧ ∑ i, ((w i : steps) : ℤ × ℤ).2 = 0) := by
          rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero]
        by_cases h1 : ∑ i, ((w i : steps) : ℤ × ℤ).1 = 0 <;>
        by_cases h2 : ∑ i, ((w i : steps) : ℤ × ℤ).2 = 0 <;>
        simp [h1, h2, hpair]
        ring
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 1
      unfold a
      rw [Fintype.card_subtype]
    · intro w _
      exact (by fun_prop : Continuous fun θ : ℝ =>
        Complex.exp (Complex.I * ((∑ i, ((w i : steps) : ℤ × ℤ).1 : ℤ) : ℂ) * θ) *
          (if (∑ i, ((w i : steps) : ℤ × ℤ).2) = 0 then (2 * Real.pi : ℂ) else 0)).intervalIntegrable _ _
  have hRHS : (∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
      ((12 * f θ φ : ℝ) : ℂ) ^ (2 * n)) =
      (((144 : ℝ) ^ n * ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        (f θ φ) ^ (2 * n) : ℝ) : ℂ) := by
    have hpow2 : ∀ θ φ : ℝ, ((12 * f θ φ : ℝ) : ℂ) ^ (2 * n) =
        ((((144 : ℝ) ^ n * (f θ φ) ^ (2 * n)) : ℝ) : ℂ) := by
      intro θ φ
      push_cast
      rw [mul_pow, pow_mul]
      norm_num
    simp_rw [hpow2, intervalIntegral.integral_ofReal]
    congr 1
    simp_rw [intervalIntegral.integral_const_mul]
  have hC' : (((a n : ℝ) * (4 * Real.pi ^ 2) : ℝ) : ℂ) =
      (((144 : ℝ) ^ n * ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        (f θ φ) ^ (2 * n) : ℝ) : ℂ) := by
    rw [← hRHS, ← hC]
    push_cast
    rfl
  exact Complex.ofReal_injective hC'

/-! ### Step 2: Periodicity reduction to `[-π / 2, π / 2]^2` -/

private lemma f_add_pi_left (θ φ : ℝ) : f (θ + Real.pi) φ = -f θ φ := by
  unfold f
  have h3 : 3 * (θ + Real.pi) = 3 * θ + Real.pi + 2 * Real.pi := by ring
  rw [h3, Real.cos_add_two_pi, Real.cos_add_pi, Real.cos_add_pi]
  ring

private lemma f_add_pi_right (θ φ : ℝ) : f θ (φ + Real.pi) = -f θ φ := by
  unfold f
  have h3 : 3 * (φ + Real.pi) = 3 * φ + Real.pi + 2 * Real.pi := by ring
  rw [h3, Real.cos_add_two_pi, Real.cos_add_pi, Real.cos_add_pi]
  ring

private lemma integral_pi_periodic {h : ℝ → ℝ} (hc : Continuous h)
    (hp : ∀ x, h (x + Real.pi) = h x) :
    ∫ x in (-Real.pi)..Real.pi, h x = 2 * ∫ x in (-Real.pi / 2)..(Real.pi / 2), h x := by
  have hint : ∀ a b, IntervalIntegrable h volume a b := fun a b => hc.intervalIntegrable a b
  have hsplit : ∫ x in (-Real.pi)..Real.pi, h x =
      (∫ x in (-Real.pi)..(-Real.pi / 2), h x) +
      (∫ x in (-Real.pi / 2)..(Real.pi / 2), h x) +
      (∫ x in (Real.pi / 2)..Real.pi, h x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
        intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have hleft : ∫ x in (-Real.pi)..(-Real.pi / 2), h x = ∫ x in (0 : ℝ)..(Real.pi / 2), h x := by
    have h1 := intervalIntegral.integral_comp_add_right h Real.pi
      (a := -Real.pi) (b := -Real.pi / 2)
    simp only [hp] at h1
    rw [h1]
    congr 1 <;> ring
  have hright : ∫ x in (Real.pi / 2)..Real.pi, h x = ∫ x in (-Real.pi / 2)..(0 : ℝ), h x := by
    have h1 := intervalIntegral.integral_comp_add_right h (-Real.pi)
      (a := Real.pi / 2) (b := Real.pi)
    have hpm : ∀ x, h (x + -Real.pi) = h x := fun x => by
      have := hp (x + -Real.pi)
      simpa using this.symm
    simp only [hpm] at h1
    rw [h1]
    congr 1 <;> ring
  have hcomb : (∫ x in (-Real.pi / 2)..(0 : ℝ), h x) + (∫ x in (0 : ℝ)..(Real.pi / 2), h x) =
      ∫ x in (-Real.pi / 2)..(Real.pi / 2), h x :=
    intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
  linarith

private lemma a_eq_half_square (n : ℕ) :
    (a n : ℝ) = (144 : ℝ) ^ n / Real.pi ^ 2 *
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2), ∫ φ in (-Real.pi / 2)..(Real.pi / 2),
        (f θ φ) ^ (2 * n) := by
  have hF := fourier_repr n
  have hpow_neg : ∀ x : ℝ, (-x) ^ (2 * n) = x ^ (2 * n) := fun x => by
    rw [pow_mul, neg_sq, ← pow_mul]
  have hinner : ∀ θ : ℝ,
      ∫ φ in (-Real.pi)..Real.pi, (f θ φ) ^ (2 * n) =
        2 * ∫ φ in (-Real.pi / 2)..(Real.pi / 2), (f θ φ) ^ (2 * n) := by
    intro θ
    apply integral_pi_periodic
    · exact (continuous_f.comp (continuous_const.prodMk continuous_id)).pow (2 * n)
    · intro φ; rw [f_add_pi_right, hpow_neg]
  simp_rw [hinner] at hF
  rw [intervalIntegral.integral_const_mul] at hF
  have houter_cont : Continuous fun θ : ℝ =>
      ∫ φ in (-Real.pi / 2)..(Real.pi / 2), (f θ φ) ^ (2 * n) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (continuous_f.pow (2 * n))
  have houter_per : ∀ θ : ℝ,
      ∫ φ in (-Real.pi / 2)..(Real.pi / 2), (f (θ + Real.pi) φ) ^ (2 * n) =
      ∫ φ in (-Real.pi / 2)..(Real.pi / 2), (f θ φ) ^ (2 * n) := by
    intro θ
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [f_add_pi_left, hpow_neg]
  rw [integral_pi_periodic houter_cont houter_per] at hF
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp [hpi] at hF ⊢
  linarith

/-! ### Step 3: Bounds on `f` and local quadratic behavior -/

private lemma abs_f_le_one (θ φ : ℝ) : |f θ φ| ≤ 1 := by
  unfold f
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h1 : |Real.cos (3 * θ) * Real.cos (3 * φ)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : |Real.cos (3 * θ) * Real.cos φ| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have h3 : |Real.cos θ * Real.cos (3 * φ)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have htri : |Real.cos (3 * θ) * Real.cos (3 * φ) + Real.cos (3 * θ) * Real.cos φ +
      Real.cos θ * Real.cos (3 * φ)| ≤
      |Real.cos (3 * θ) * Real.cos (3 * φ)| + |Real.cos (3 * θ) * Real.cos φ| +
      |Real.cos θ * Real.cos (3 * φ)| := by
    calc |Real.cos (3 * θ) * Real.cos (3 * φ) + Real.cos (3 * θ) * Real.cos φ +
            Real.cos θ * Real.cos (3 * φ)|
        ≤ |Real.cos (3 * θ) * Real.cos (3 * φ) + Real.cos (3 * θ) * Real.cos φ| +
            |Real.cos θ * Real.cos (3 * φ)| := abs_add_le _ _
      _ ≤ |Real.cos (3 * θ) * Real.cos (3 * φ)| + |Real.cos (3 * θ) * Real.cos φ| +
            |Real.cos θ * Real.cos (3 * φ)| := by linarith [abs_add_le (Real.cos (3 * θ) * Real.cos (3 * φ)) (Real.cos (3 * θ) * Real.cos φ)]
  linarith

private lemma cos_eq_one_iff_zero_on_half_pi {x : ℝ} (hx : x ∈ Icc (-Real.pi / 2) (Real.pi / 2)) :
    |Real.cos x| = 1 → x = 0 := by
  intro h
  have hcos_nonneg : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩
  rw [abs_of_nonneg hcos_nonneg] at h
  by_contra hne
  have hpos : 0 < |x| := abs_pos.mpr hne
  have hle : |x| ≤ Real.pi := by
    have : |x| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    linarith [Real.pi_pos]
  have hlt : Real.cos |x| < Real.cos 0 :=
    Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨hpos.le, hle⟩ hpos
  rw [Real.cos_abs, Real.cos_zero] at hlt
  linarith

private lemma abs_f_lt_one_of_ne_zero {θ φ : ℝ}
    (hθ : θ ∈ Icc (-Real.pi / 2) (Real.pi / 2))
    (hφ : φ ∈ Icc (-Real.pi / 2) (Real.pi / 2))
    (hne : (θ, φ) ≠ (0, 0)) : |f θ φ| < 1 := by
  refine lt_of_le_of_ne (abs_f_le_one θ φ) ?_
  intro heq
  unfold f at heq
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at heq
  have hsum : |Real.cos (3 * θ) * Real.cos (3 * φ) + Real.cos (3 * θ) * Real.cos φ +
      Real.cos θ * Real.cos (3 * φ)| = 3 := by linarith
  have h1 : |Real.cos (3 * θ) * Real.cos (3 * φ)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : |Real.cos (3 * θ) * Real.cos φ| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have h3 : |Real.cos θ * Real.cos (3 * φ)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have htri : |Real.cos (3 * θ) * Real.cos (3 * φ) + Real.cos (3 * θ) * Real.cos φ +
      Real.cos θ * Real.cos (3 * φ)| ≤
      |Real.cos (3 * θ) * Real.cos (3 * φ)| + |Real.cos (3 * θ) * Real.cos φ| +
      |Real.cos θ * Real.cos (3 * φ)| := by
    calc _ ≤ |Real.cos (3 * θ) * Real.cos (3 * φ) + Real.cos (3 * θ) * Real.cos φ| +
              |Real.cos θ * Real.cos (3 * φ)| := abs_add_le _ _
      _ ≤ _ := by linarith [abs_add_le (Real.cos (3 * θ) * Real.cos (3 * φ)) (Real.cos (3 * θ) * Real.cos φ)]
  have h2eq : |Real.cos (3 * θ)| * |Real.cos φ| = 1 := by
    rw [← abs_mul]; linarith
  have h3eq : |Real.cos θ| * |Real.cos (3 * φ)| = 1 := by
    rw [← abs_mul]; linarith
  have hcθ : |Real.cos θ| = 1 := by
    nlinarith [Real.abs_cos_le_one θ, Real.abs_cos_le_one (3 * φ),
               abs_nonneg (Real.cos θ), abs_nonneg (Real.cos (3 * φ))]
  have hcφ : |Real.cos φ| = 1 := by
    nlinarith [Real.abs_cos_le_one (3 * θ), Real.abs_cos_le_one φ,
               abs_nonneg (Real.cos (3 * θ)), abs_nonneg (Real.cos φ)]
  exact hne (Prod.ext (cos_eq_one_iff_zero_on_half_pi hθ hcθ)
    (cos_eq_one_iff_zero_on_half_pi hφ hcφ))

private lemma one_sub_sq_div_two_le_cos (t : ℝ) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  suffices h : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x by
    simpa [Real.cos_abs, sq_abs] using h |t| (abs_nonneg t)
  intro x hx
  have hmono : MonotoneOn (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro u hu
      have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
      have hd : HasDerivAt (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2)) (-Real.sin u + u) u := by
        have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-(2 * u ^ 1 / 2)) u :=
          ((hasDerivAt_pow 2 u).div_const 2).const_sub 1
        have h2 : HasDerivAt (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2))
            (-Real.sin u - -(2 * u ^ 1 / 2)) u :=
          (Real.hasDerivAt_cos u).sub h1
        have heq : -Real.sin u - -(2 * u ^ 1 / 2) = -Real.sin u + u := by ring
        rwa [heq] at h2
      rw [hd.deriv]
      linarith [Real.sin_le hu0]
  have h0 := hmono (le_refl (0 : ℝ)) hx hx
  simp only [Real.cos_zero] at h0
  linarith

private lemma cos_le_one_sub_sq_div_two_add_pow_four (t : ℝ) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  suffices h : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 by
    have habs : |t| ^ 4 = t ^ 4 := by
      have : |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    simpa [Real.cos_abs, sq_abs, habs] using h |t| (abs_nonneg t)
  intro x hx
  have hsin : ∀ u : ℝ, 0 ≤ u → u - u ^ 3 / 6 ≤ Real.sin u := by
    intro u hu
    have hmono : MonotoneOn (fun v : ℝ => Real.sin v - (v - v ^ 3 / 6)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro v _
        have hd : HasDerivAt (fun v : ℝ => Real.sin v - (v - v ^ 3 / 6))
            (Real.cos v - (1 - v ^ 2 / 2)) v := by
          have h1 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 6) (1 - 3 * v ^ 2 / 6) v :=
            (hasDerivAt_id v).sub ((hasDerivAt_pow 3 v).div_const 6)
          have h2 : HasDerivAt (fun v : ℝ => Real.sin v - (v - v ^ 3 / 6))
              (Real.cos v - (1 - 3 * v ^ 2 / 6)) v :=
            (Real.hasDerivAt_sin v).sub h1
          have heq : Real.cos v - (1 - 3 * v ^ 2 / 6) = Real.cos v - (1 - v ^ 2 / 2) := by ring
          rwa [heq] at h2
        rw [hd.deriv]
        linarith [one_sub_sq_div_two_le_cos v]
    have h0 := hmono (le_refl (0 : ℝ)) hu hu
    simp only [Real.sin_zero] at h0
    linarith
  have hmono : MonotoneOn (fun u : ℝ => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro u hu
      have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
      have hd : HasDerivAt (fun u : ℝ => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
          (Real.sin u - (u - u ^ 3 / 6)) u := by
        have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24)
            (-(2 * u ^ 1 / 2) + 4 * u ^ 3 / 24) u :=
          (((hasDerivAt_pow 2 u).div_const 2).const_sub 1).add
            ((hasDerivAt_pow 4 u).div_const 24)
        have h2 : HasDerivAt (fun u : ℝ => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
            (-(2 * u ^ 1 / 2) + 4 * u ^ 3 / 24 - (-Real.sin u)) u :=
          h1.sub (Real.hasDerivAt_cos u)
        have heq : -(2 * u ^ 1 / 2) + 4 * u ^ 3 / 24 - (-Real.sin u) =
            Real.sin u - (u - u ^ 3 / 6) := by ring
        rwa [heq] at h2
      rw [hd.deriv]
      linarith [hsin u hu0]
  have h0 := hmono (le_refl (0 : ℝ)) hx hx
  simp only [Real.cos_zero] at h0
  linarith

private lemma cos_mul_cos_bounds {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    1 - (a ^ 2 + b ^ 2) / 2 ≤ Real.cos a * Real.cos b ∧
      Real.cos a * Real.cos b ≤ 1 - (a ^ 2 + b ^ 2) / 2 + (a ^ 2 + b ^ 2) ^ 2 := by
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [sq_abs a, abs_nonneg a]
  have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_abs b, abs_nonneg b]
  have hca_lo : 1 - a ^ 2 / 2 ≤ Real.cos a := one_sub_sq_div_two_le_cos a
  have hcb_lo : 1 - b ^ 2 / 2 ≤ Real.cos b := one_sub_sq_div_two_le_cos b
  have hca_hi : Real.cos a ≤ 1 - a ^ 2 / 2 + a ^ 4 / 24 :=
    cos_le_one_sub_sq_div_two_add_pow_four a
  have hcb_hi : Real.cos b ≤ 1 - b ^ 2 / 2 + b ^ 4 / 24 :=
    cos_le_one_sub_sq_div_two_add_pow_four b
  have hca_pos : 0 ≤ Real.cos a := by linarith
  have hcb_pos : 0 ≤ Real.cos b := by linarith
  constructor
  · nlinarith [sq_nonneg a, sq_nonneg b]
  · have hprod : Real.cos a * Real.cos b ≤
        (1 - a ^ 2 / 2 + a ^ 4 / 24) * (1 - b ^ 2 / 2 + b ^ 4 / 24) :=
      mul_le_mul hca_hi hcb_hi hcb_pos (by nlinarith [sq_nonneg a])
    have ha4 : a ^ 4 ≤ a ^ 2 := by nlinarith [sq_nonneg a]
    have hb4 : b ^ 4 ≤ b ^ 2 := by nlinarith [sq_nonneg b]
    have ha4b4 : a ^ 4 * b ^ 4 ≤ a ^ 2 * b ^ 4 := by nlinarith [sq_nonneg (b ^ 2)]
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a ^ 2), sq_nonneg (b ^ 2),
      mul_nonneg (sq_nonneg a) (sq_nonneg b),
      mul_nonneg (sq_nonneg a) (sq_nonneg (b ^ 2)),
      mul_nonneg (sq_nonneg (a ^ 2)) (sq_nonneg b)]

/-- Radius of the local neighborhood around `(0, 0)`. -/
private noncomputable def δ : ℝ := 1 / 10

private lemma δ_pos : 0 < δ := by unfold δ; norm_num

private lemma δ_lt_half_pi : δ < Real.pi / 2 := by
  unfold δ; linarith [Real.pi_gt_three]

private lemma f_local_bounds {θ φ : ℝ} (hθ : |θ| ≤ δ) (hφ : |φ| ≤ δ) :
    1 - 19 / 6 * (θ ^ 2 + φ ^ 2) ≤ f θ φ ∧
      f θ φ ≤ 1 - 19 / 6 * (θ ^ 2 + φ ^ 2) + 81 * (θ ^ 2 + φ ^ 2) ^ 2 := by
  have hθ1 : |θ| ≤ 1 := by unfold δ at hθ; linarith
  have hφ1 : |φ| ≤ 1 := by unfold δ at hφ; linarith
  have h3θ : |3 * θ| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; unfold δ at hθ; linarith
  have h3φ : |3 * φ| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; unfold δ at hφ; linarith
  have h1 := cos_mul_cos_bounds h3θ h3φ
  have h2 := cos_mul_cos_bounds h3θ hφ1
  have h3 := cos_mul_cos_bounds hθ1 h3φ
  unfold f
  constructor
  · linarith
  · have hq1 : ((3 * θ) ^ 2 + (3 * φ) ^ 2) ^ 2 = 81 * (θ ^ 2 + φ ^ 2) ^ 2 := by ring
    have hq2 : ((3 * θ) ^ 2 + φ ^ 2) ^ 2 ≤ 81 * (θ ^ 2 + φ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg θ, sq_nonneg φ]
    have hq3 : (θ ^ 2 + (3 * φ) ^ 2) ^ 2 ≤ 81 * (θ ^ 2 + φ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg θ, sq_nonneg φ]
    linarith

private lemma f_nonneg_and_le_exp {θ φ : ℝ} (hθ : |θ| ≤ δ) (hφ : |φ| ≤ δ) :
    0 ≤ f θ φ ∧ f θ φ ≤ Real.exp (-(θ ^ 2 + φ ^ 2)) := by
  have hloc := f_local_bounds hθ hφ
  have hr2 : θ ^ 2 + φ ^ 2 ≤ 1 / 50 := by
    unfold δ at hθ hφ
    have h1 : θ ^ 2 ≤ 1 / 100 := by nlinarith [sq_abs θ, abs_nonneg θ]
    have h2 : φ ^ 2 ≤ 1 / 100 := by nlinarith [sq_abs φ, abs_nonneg φ]
    linarith
  constructor
  · linarith
  · have hlin : f θ φ ≤ 1 - (θ ^ 2 + φ ^ 2) := by
      nlinarith [sq_nonneg θ, sq_nonneg φ]
    have hexp : 1 - (θ ^ 2 + φ ^ 2) ≤ Real.exp (-(θ ^ 2 + φ ^ 2)) := by
      linarith [Real.add_one_le_exp (-(θ ^ 2 + φ ^ 2))]
    linarith

private lemma tendsto_f_pow_scaled (u v : ℝ) :
    Tendsto (fun n : ℕ => (f (u / Real.sqrt n) (v / Real.sqrt n)) ^ (2 * n))
      atTop (𝓝 (Real.exp (-(19 / 3) * (u ^ 2 + v ^ 2)))) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv_u : Tendsto (fun n : ℕ => u / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hdiv_v : Tendsto (fun n : ℕ => v / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hev_u : ∀ᶠ n : ℕ in atTop, |u / Real.sqrt n| ≤ δ := by
    have := hdiv_u.eventually (Metric.ball_mem_nhds 0 δ_pos)
    filter_upwards [this] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact le_of_lt hn
  have hev_v : ∀ᶠ n : ℕ in atTop, |v / Real.sqrt n| ≤ δ := by
    have := hdiv_v.eventually (Metric.ball_mem_nhds 0 δ_pos)
    filter_upwards [this] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact le_of_lt hn
  have hev_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Nat.cast_pos.mpr hn
  have hx_tendsto : Tendsto (fun n : ℕ => f (u / Real.sqrt n) (v / Real.sqrt n)) atTop (𝓝 1) := by
    have hcomp : Tendsto (fun n : ℕ => (fun p : ℝ × ℝ => f p.1 p.2) (u / Real.sqrt n, v / Real.sqrt n))
        atTop (𝓝 ((fun p : ℝ × ℝ => f p.1 p.2) (0, 0))) :=
      continuous_f.continuousAt.tendsto.comp (hdiv_u.prodMk_nhds hdiv_v)
    have hf0 : f 0 0 = 1 := by unfold f; norm_num
    simpa only [hf0] using hcomp
  have hlog : Tendsto (fun n : ℕ => (2 * (n : ℝ)) * Real.log (f (u / Real.sqrt n) (v / Real.sqrt n)))
      atTop (𝓝 (-(19 / 3) * (u ^ 2 + v ^ 2))) := by
    have hlo_lim : Tendsto (fun n : ℕ => -(19 / 3) * (u ^ 2 + v ^ 2) /
        f (u / Real.sqrt n) (v / Real.sqrt n)) atTop (𝓝 (-(19 / 3) * (u ^ 2 + v ^ 2))) := by
      have h := (tendsto_const_nhds (x := -(19 / 3) * (u ^ 2 + v ^ 2))).div hx_tendsto one_ne_zero
      rw [div_one] at h
      exact h.congr fun _ => rfl
    have hhi_lim : Tendsto (fun n : ℕ => -(19 / 3) * (u ^ 2 + v ^ 2) +
        162 * (u ^ 2 + v ^ 2) ^ 2 / (n : ℝ)) atTop (𝓝 (-(19 / 3) * (u ^ 2 + v ^ 2))) := by
      have h0 : Tendsto (fun n : ℕ => 162 * (u ^ 2 + v ^ 2) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [add_zero] using (tendsto_const_nhds (x := -(19 / 3) * (u ^ 2 + v ^ 2))).add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [hev_u, hev_v, hev_pos] with n hu hv hn
      have hloc := f_local_bounds hu hv
      have hsq : (u / Real.sqrt n) ^ 2 + (v / Real.sqrt n) ^ 2 = (u ^ 2 + v ^ 2) / (n : ℝ) := by
        rw [div_pow, div_pow, Real.sq_sqrt hn.le, ← add_div]
      rw [hsq] at hloc
      have hfx_pos : 0 < f (u / Real.sqrt n) (v / Real.sqrt n) := by
        have hr2 : (u / Real.sqrt n) ^ 2 + (v / Real.sqrt n) ^ 2 ≤ 1 / 50 := by
          unfold δ at hu hv
          have h1 : (u / Real.sqrt n) ^ 2 ≤ 1 / 100 := by
            nlinarith [sq_abs (u / Real.sqrt n), abs_nonneg (u / Real.sqrt n)]
          have h2 : (v / Real.sqrt n) ^ 2 ≤ 1 / 100 := by
            nlinarith [sq_abs (v / Real.sqrt n), abs_nonneg (v / Real.sqrt n)]
          linarith
        rw [hsq] at hr2
        linarith [hloc.1]
      have hlog_lo : 1 - (f (u / Real.sqrt n) (v / Real.sqrt n))⁻¹ ≤
          Real.log (f (u / Real.sqrt n) (v / Real.sqrt n)) :=
        Real.one_sub_inv_le_log_of_pos hfx_pos
      have h1 : (2 * (n : ℝ)) * (1 - (f (u / Real.sqrt n) (v / Real.sqrt n))⁻¹) =
          (2 * (n : ℝ)) * (f (u / Real.sqrt n) (v / Real.sqrt n) - 1) /
            f (u / Real.sqrt n) (v / Real.sqrt n) := by
        field_simp [hfx_pos.ne']
      have h2 : -(19 / 3) * (u ^ 2 + v ^ 2) ≤
          (2 * (n : ℝ)) * (f (u / Real.sqrt n) (v / Real.sqrt n) - 1) := by
        have : (2 * (n : ℝ)) * (-(19 / 6) * ((u ^ 2 + v ^ 2) / (n : ℝ))) =
            -(19 / 3) * (u ^ 2 + v ^ 2) := by
          field_simp [hn.ne']
          ring
        nlinarith [hloc.1]
      calc -(19 / 3) * (u ^ 2 + v ^ 2) / f (u / Real.sqrt n) (v / Real.sqrt n)
          ≤ (2 * (n : ℝ)) * (f (u / Real.sqrt n) (v / Real.sqrt n) - 1) /
              f (u / Real.sqrt n) (v / Real.sqrt n) :=
            div_le_div_of_nonneg_right h2 hfx_pos.le
        _ = (2 * (n : ℝ)) * (1 - (f (u / Real.sqrt n) (v / Real.sqrt n))⁻¹) := h1.symm
        _ ≤ (2 * (n : ℝ)) * Real.log (f (u / Real.sqrt n) (v / Real.sqrt n)) :=
            mul_le_mul_of_nonneg_left hlog_lo (by linarith)
    · filter_upwards [hev_u, hev_v, hev_pos] with n hu hv hn
      have hloc := f_local_bounds hu hv
      have hsq : (u / Real.sqrt n) ^ 2 + (v / Real.sqrt n) ^ 2 = (u ^ 2 + v ^ 2) / (n : ℝ) := by
        rw [div_pow, div_pow, Real.sq_sqrt hn.le, ← add_div]
      rw [hsq] at hloc
      have hfx_pos : 0 < f (u / Real.sqrt n) (v / Real.sqrt n) := by
        have hr2 : (u / Real.sqrt n) ^ 2 + (v / Real.sqrt n) ^ 2 ≤ 1 / 50 := by
          unfold δ at hu hv
          have h1 : (u / Real.sqrt n) ^ 2 ≤ 1 / 100 := by
            nlinarith [sq_abs (u / Real.sqrt n), abs_nonneg (u / Real.sqrt n)]
          have h2 : (v / Real.sqrt n) ^ 2 ≤ 1 / 100 := by
            nlinarith [sq_abs (v / Real.sqrt n), abs_nonneg (v / Real.sqrt n)]
          linarith
        rw [hsq] at hr2
        linarith [hloc.1]
      have hlog_hi : Real.log (f (u / Real.sqrt n) (v / Real.sqrt n)) ≤
          f (u / Real.sqrt n) (v / Real.sqrt n) - 1 :=
        Real.log_le_sub_one_of_pos hfx_pos
      have h3 : (2 * (n : ℝ)) * (-(19 / 6) * ((u ^ 2 + v ^ 2) / (n : ℝ)) +
          81 * ((u ^ 2 + v ^ 2) / (n : ℝ)) ^ 2) =
          -(19 / 3) * (u ^ 2 + v ^ 2) + 162 * (u ^ 2 + v ^ 2) ^ 2 / (n : ℝ) := by
        field_simp [hn.ne']
        ring
      calc (2 * (n : ℝ)) * Real.log (f (u / Real.sqrt n) (v / Real.sqrt n))
          ≤ (2 * (n : ℝ)) * (f (u / Real.sqrt n) (v / Real.sqrt n) - 1) :=
            mul_le_mul_of_nonneg_left hlog_hi (by linarith)
        _ ≤ (2 * (n : ℝ)) * (-(19 / 6) * ((u ^ 2 + v ^ 2) / (n : ℝ)) +
              81 * ((u ^ 2 + v ^ 2) / (n : ℝ)) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            linarith [hloc.2]
        _ = -(19 / 3) * (u ^ 2 + v ^ 2) + 162 * (u ^ 2 + v ^ 2) ^ 2 / (n : ℝ) := h3
  have hexp_lim := Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp_lim.congr' ?_
  filter_upwards [hev_u, hev_v, hev_pos] with n hu hv hn
  have hloc := f_local_bounds hu hv
  have hfx_pos : 0 < f (u / Real.sqrt n) (v / Real.sqrt n) := by
    have hr2 : (u / Real.sqrt n) ^ 2 + (v / Real.sqrt n) ^ 2 ≤ 1 / 50 := by
      unfold δ at hu hv
      have h1 : (u / Real.sqrt n) ^ 2 ≤ 1 / 100 := by
        nlinarith [sq_abs (u / Real.sqrt n), abs_nonneg (u / Real.sqrt n)]
      have h2 : (v / Real.sqrt n) ^ 2 ≤ 1 / 100 := by
        nlinarith [sq_abs (v / Real.sqrt n), abs_nonneg (v / Real.sqrt n)]
      linarith
    linarith [hloc.1]
  simp only [Function.comp_apply]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hfx_pos]
  congr 1
  push_cast
  ring

/-! ### Step 4: Tail decay and dominated convergence on `[-δ, δ]^2` -/

private lemma integral_box_eq_iterated {a b : ℝ} (hab : a ≤ b) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) :
    ∫ p in Icc a b ×ˢ Icc a b, g p = ∫ x in a..b, ∫ y in a..b, g (x, y) := by
  have hint : IntegrableOn g (Icc a b ×ˢ Icc a b) (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using
      hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod g hint]
  simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma tendsto_tail_integral :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * ∫ p in (Icc (-Real.pi / 2) (Real.pi / 2) ×ˢ Icc (-Real.pi / 2) (Real.pi / 2)) \
        (Icc (-δ) δ ×ˢ Icc (-δ) δ), (f p.1 p.2) ^ (2 * n)) atTop (𝓝 0) := by
  let S : Set (ℝ × ℝ) := Icc (-Real.pi / 2) (Real.pi / 2) ×ˢ Icc (-Real.pi / 2) (Real.pi / 2)
  let D : Set (ℝ × ℝ) := Icc (-δ) δ ×ˢ Icc (-δ) δ
  let K : Set (ℝ × ℝ) := S \ (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).diff (isOpen_Ioo.prod isOpen_Ioo)
  have hK_nonempty : K.Nonempty := by
    refine ⟨(Real.pi / 2, 0), ?_, ?_⟩
    · exact ⟨⟨by linarith [Real.pi_pos], le_rfl⟩,
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
    · intro h
      linarith [h.1.2, δ_lt_half_pi]
  obtain ⟨⟨p₁, p₂⟩, hp₀K, hp₀max⟩ := hK_compact.exists_isMaxOn hK_nonempty
    (continuous_abs.comp continuous_f).continuousOn
  set ρ := |f p₁ p₂|
  have hρ_nonneg : 0 ≤ ρ := abs_nonneg _
  have hρ_lt_one : ρ < 1 := by
    apply abs_f_lt_one_of_ne_zero hp₀K.1.1 hp₀K.1.2
    intro h0
    apply hp₀K.2
    rw [h0]
    exact ⟨⟨by linarith [δ_pos], δ_pos⟩, ⟨by linarith [δ_pos], δ_pos⟩⟩
  have hSD_sub_K : S \ D ⊆ K := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    intro hopen
    exact hp.2 ⟨⟨hopen.1.1.le, hopen.1.2.le⟩, ⟨hopen.2.1.le, hopen.2.2.le⟩⟩
  have hbound : ∀ n : ℕ,
      |(n : ℝ) * ∫ p in S \ D, (f p.1 p.2) ^ (2 * n)| ≤
        (n : ℝ) * (Real.pi ^ 2 * (ρ ^ 2) ^ n) := by
    intro n
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    have hpt : ∀ p ∈ S \ D, ‖(f p.1 p.2) ^ (2 * n)‖ ≤ (ρ ^ 2) ^ n := by
      intro p hp
      rw [Real.norm_eq_abs, abs_pow, pow_mul]
      have hfp : |f p.1 p.2| ≤ ρ := hp₀max (hSD_sub_K hp)
      have hsq : |f p.1 p.2| ^ 2 ≤ ρ ^ 2 := by nlinarith [abs_nonneg (f p.1 p.2)]
      exact pow_le_pow_left₀ (sq_nonneg _) hsq n
    have hfin : volume (S \ D) < ⊤ :=
      lt_of_le_of_lt (measure_mono sdiff_subset)
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S \ D)
      (C := (ρ ^ 2) ^ n) hfin hpt
    rw [Real.norm_eq_abs] at hle
    have hvol : (volume (S \ D)).toReal ≤ Real.pi ^ 2 := by
      have h1 : volume (S \ D) ≤ volume S := measure_mono sdiff_subset
      have hS_vol : volume S = ENNReal.ofReal (Real.pi ^ 2) := by
        simp only [S, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        rw [← ENNReal.ofReal_mul (by linarith [Real.pi_pos])]
        congr 1
        ring
      rw [hS_vol] at h1
      calc (volume (S \ D)).toReal
          ≤ (ENNReal.ofReal (Real.pi ^ 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        _ = Real.pi ^ 2 := ENNReal.toReal_ofReal (sq_nonneg _)
    calc |∫ p in S \ D, (f p.1 p.2) ^ (2 * n)|
        ≤ (ρ ^ 2) ^ n * (volume (S \ D)).toReal := hle
      _ ≤ (ρ ^ 2) ^ n * Real.pi ^ 2 := mul_le_mul_of_nonneg_left hvol (pow_nonneg (sq_nonneg _) _)
      _ = Real.pi ^ 2 * (ρ ^ 2) ^ n := mul_comm _ _
  have hlim_zero : Tendsto (fun n : ℕ => (n : ℝ) * (Real.pi ^ 2 * (ρ ^ 2) ^ n)) atTop (𝓝 0) := by
    have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) * (ρ ^ 2) ^ n) atTop (𝓝 0) := by
      by_cases hρ0 : ρ = 0
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        simp [hρ0, zero_pow (by omega : n ≠ 0)]
      · have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_ne_zero hρ0
        have hinv : 1 < (ρ ^ 2)⁻¹ := one_lt_inv₀ hρ2_pos |>.mpr hρ2_lt
        have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hinv
        simpa [div_eq_mul_inv, inv_pow] using h
    have h2 : Tendsto (fun n : ℕ => Real.pi ^ 2 * ((n : ℝ) * (ρ ^ 2) ^ n)) atTop (𝓝 (Real.pi ^ 2 * 0)) :=
      hpow.const_mul (Real.pi ^ 2)
    rw [mul_zero] at h2
    exact h2.congr fun n => by ring
  refine squeeze_zero_norm (fun n => ?_) hlim_zero
  rw [Real.norm_eq_abs]
  exact hbound n

private lemma tendsto_local_integral :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * ∫ p in Icc (-δ) δ ×ˢ Icc (-δ) δ, (f p.1 p.2) ^ (2 * n))
      atTop (𝓝 (3 * Real.pi / 19)) := by
  let F : ℕ → ℝ × ℝ → ℝ := fun n p =>
    (Icc (-δ * Real.sqrt n) (δ * Real.sqrt n) ×ˢ Icc (-δ * Real.sqrt n) (δ * Real.sqrt n)).indicator
      (fun q => (f (q.1 / Real.sqrt n) (q.2 / Real.sqrt n)) ^ (2 * n)) p
  let bound : ℝ × ℝ → ℝ := fun p => Real.exp (-2 * (p.1 ^ 2 + p.2 ^ 2))
  let lim : ℝ × ℝ → ℝ := fun p => Real.exp (-(19 / 3) * (p.1 ^ 2 + p.2 ^ 2))
  have heq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * ∫ p in Icc (-δ) δ ×ˢ Icc (-δ) δ, (f p.1 p.2) ^ (2 * n) =
        ∫ p : ℝ × ℝ, F n p := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hδ_le : -δ ≤ δ := by linarith [δ_pos]
    have hsδ_le : -δ * Real.sqrt n ≤ δ * Real.sqrt n := by nlinarith
    have hcont_pow : Continuous fun p : ℝ × ℝ => (f p.1 p.2) ^ (2 * n) :=
      continuous_f.pow (2 * n)
    rw [integral_box_eq_iterated hδ_le hcont_pow]
    have hchg : ∀ θ : ℝ,
        Real.sqrt n * ∫ φ in (-δ)..δ, (f θ φ) ^ (2 * n) =
          ∫ v in (-δ * Real.sqrt n)..(δ * Real.sqrt n), (f θ (v / Real.sqrt n)) ^ (2 * n) := by
      intro θ
      have h := intervalIntegral.integral_comp_div (fun φ => (f θ φ) ^ (2 * n))
        (a := -δ * Real.sqrt n) (b := δ * Real.sqrt n) hs_pos.ne'
      rw [mul_div_cancel_right₀ _ hs_pos.ne', mul_div_cancel_right₀ _ hs_pos.ne'] at h
      exact h.symm
    have h1 : (n : ℝ) * ∫ θ in (-δ)..δ, ∫ φ in (-δ)..δ, (f θ φ) ^ (2 * n) =
        Real.sqrt n * ∫ θ in (-δ)..δ, (Real.sqrt n * ∫ φ in (-δ)..δ, (f θ φ) ^ (2 * n)) := by
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, Real.mul_self_sqrt hn_pos.le]
    rw [h1]
    simp_rw [hchg]
    have h2 := intervalIntegral.integral_comp_div
      (fun θ => ∫ v in (-δ * Real.sqrt n)..(δ * Real.sqrt n), (f θ (v / Real.sqrt n)) ^ (2 * n))
      (a := -δ * Real.sqrt n) (b := δ * Real.sqrt n) hs_pos.ne'
    rw [mul_div_cancel_right₀ _ hs_pos.ne', mul_div_cancel_right₀ _ hs_pos.ne', smul_eq_mul] at h2
    rw [← h2]
    have hcont_sc : Continuous fun p : ℝ × ℝ =>
        (f (p.1 / Real.sqrt n) (p.2 / Real.sqrt n)) ^ (2 * n) := by
      have : Continuous fun p : ℝ × ℝ => (p.1 / Real.sqrt n, p.2 / Real.sqrt n) := by fun_prop
      exact (continuous_f.comp this).pow (2 * n)
    rw [← integral_box_eq_iterated hsδ_le hcont_sc]
    rw [← MeasureTheory.integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    have hcont_sc : Continuous fun p : ℝ × ℝ =>
        (f (p.1 / Real.sqrt n) (p.2 / Real.sqrt n)) ^ (2 * n) := by
      have : Continuous fun p : ℝ × ℝ => (p.1 / Real.sqrt n, p.2 / Real.sqrt n) := by fun_prop
      exact (continuous_f.comp this).pow (2 * n)
    exact hcont_sc.aestronglyMeasurable.indicator (measurableSet_Icc.prod measurableSet_Icc)
  have hbound_int : Integrable bound volume := by
    have h1 : Integrable (fun x : ℝ => Real.exp (-2 * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
    have hprod : Integrable (fun p : ℝ × ℝ =>
        Real.exp (-2 * p.1 ^ 2) * Real.exp (-2 * p.2 ^ 2)) volume := by
      simpa [Measure.volume_eq_prod] using h1.mul_prod h1
    refine hprod.congr (ae_of_all _ fun p => ?_)
    simp only [bound, ← Real.exp_add]
    congr 1
    ring
  have hdom : ∀ n : ℕ, ∀ᵐ p : ℝ × ℝ, ‖F n p‖ ≤ bound p := by
    intro n
    refine ae_of_all _ fun p => ?_
    by_cases hp : p ∈ Icc (-δ * Real.sqrt n) (δ * Real.sqrt n) ×ˢ
        Icc (-δ * Real.sqrt n) (δ * Real.sqrt n)
    · simp only [F, Set.indicator_of_mem hp, Real.norm_eq_abs]
      by_cases hn : n = 0
      · subst hn
        simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, mem_prod, mem_Icc] at hp
        have hp1 : p.1 = 0 := le_antisymm hp.1.2 hp.1.1
        have hp2 : p.2 = 0 := le_antisymm hp.2.2 hp.2.1
        simp [hp1, hp2, bound]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
        have hp1 : |p.1 / Real.sqrt n| ≤ δ := by
          rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
          exact abs_le.mpr ⟨by linarith [hp.1.1], hp.1.2⟩
        have hp2 : |p.2 / Real.sqrt n| ≤ δ := by
          rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
          exact abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩
        have hfb := f_nonneg_and_le_exp hp1 hp2
        rw [abs_of_nonneg (pow_nonneg hfb.1 _)]
        calc (f (p.1 / Real.sqrt n) (p.2 / Real.sqrt n)) ^ (2 * n)
            ≤ (Real.exp (-((p.1 / Real.sqrt n) ^ 2 + (p.2 / Real.sqrt n) ^ 2))) ^ (2 * n) :=
              pow_le_pow_left₀ hfb.1 hfb.2 _
          _ = Real.exp (-2 * (p.1 ^ 2 + p.2 ^ 2)) := by
              rw [← Real.exp_nat_mul]
              congr 1
              rw [div_pow, div_pow, Real.sq_sqrt hn_pos.le]
              push_cast
              field_simp [hn_pos.ne']
    · simp only [F, Set.indicator_of_notMem hp, norm_zero]
      exact (Real.exp_pos _).le
  have hpt : ∀ᵐ p : ℝ × ℝ, Tendsto (fun n : ℕ => F n p) atTop (𝓝 (lim p)) := by
    refine ae_of_all _ fun p => ?_
    have hlim_p := tendsto_f_pow_scaled p.1 p.2
    refine hlim_p.congr' ?_
    have hsqrt : Tendsto (fun n : ℕ => δ * Real.sqrt (n : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop δ_pos
    have h1 := hsqrt.eventually_ge_atTop |p.1|
    have h2 := hsqrt.eventually_ge_atTop |p.2|
    filter_upwards [h1, h2] with n hn1 hn2
    have hmem : p ∈ Icc (-δ * Real.sqrt n) (δ * Real.sqrt n) ×ˢ
        Icc (-δ * Real.sqrt n) (δ * Real.sqrt n) := by
      have ha1 := abs_le.mp hn1
      have ha2 := abs_le.mp hn2
      exact ⟨⟨by linarith [ha1.1], ha1.2⟩, ⟨by linarith [ha2.1], ha2.2⟩⟩
    simp only [F, Set.indicator_of_mem hmem]
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence bound hmeas hbound_int
    hdom hpt
  have hgauss : ∫ p : ℝ × ℝ, lim p = 3 * Real.pi / 19 := by
    have hsplit : (fun p : ℝ × ℝ => lim p) =
        fun p : ℝ × ℝ => Real.exp (-(19 / 3) * p.1 ^ 2) * Real.exp (-(19 / 3) * p.2 ^ 2) := by
      ext p
      simp only [lim, ← Real.exp_add]
      congr 1
      ring
    rw [hsplit, Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (fun u : ℝ => Real.exp (-(19 / 3) * u ^ 2))
        (fun v : ℝ => Real.exp (-(19 / 3) * v ^ 2))]
    rw [integral_gaussian (19 / 3 : ℝ)]
    rw [Real.mul_self_sqrt (by positivity)]
    ring
  rw [hgauss] at hdct
  exact hdct.congr' (heq.mono fun n hn => hn.symm)

private lemma tendsto_n_mul_half_square :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), ∫ φ in (-Real.pi / 2)..(Real.pi / 2),
        (f θ φ) ^ (2 * n)) atTop (𝓝 (3 * Real.pi / 19)) := by
  let S : Set (ℝ × ℝ) := Icc (-Real.pi / 2) (Real.pi / 2) ×ˢ Icc (-Real.pi / 2) (Real.pi / 2)
  let D : Set (ℝ × ℝ) := Icc (-δ) δ ×ˢ Icc (-δ) δ
  have hD_sub_S : D ⊆ S := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1, δ_lt_half_pi], by linarith [hp.1.2, δ_lt_half_pi]⟩,
      ⟨by linarith [hp.2.1, δ_lt_half_pi], by linarith [hp.2.2, δ_lt_half_pi]⟩⟩
  have hsplit : ∀ n : ℕ,
      (n : ℝ) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), ∫ φ in (-Real.pi / 2)..(Real.pi / 2),
        (f θ φ) ^ (2 * n) =
      ((n : ℝ) * ∫ p in D, (f p.1 p.2) ^ (2 * n)) +
        ((n : ℝ) * ∫ p in S \ D, (f p.1 p.2) ^ (2 * n)) := by
    intro n
    have hcont_pow : Continuous fun p : ℝ × ℝ => (f p.1 p.2) ^ (2 * n) :=
      continuous_f.pow (2 * n)
    rw [← integral_box_eq_iterated (by linarith [Real.pi_pos]) hcont_pow]
    have hintS : IntegrableOn (fun p : ℝ × ℝ => (f p.1 p.2) ^ (2 * n)) S volume :=
      hcont_pow.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hUnion : D ∪ (S \ D) = S := Set.union_sdiff_cancel hD_sub_S
    have hInt : ∫ p in S, (f p.1 p.2) ^ (2 * n) =
        (∫ p in D, (f p.1 p.2) ^ (2 * n)) + (∫ p in S \ D, (f p.1 p.2) ^ (2 * n)) := by
      calc ∫ p in S, (f p.1 p.2) ^ (2 * n)
          = ∫ p in D ∪ (S \ D), (f p.1 p.2) ^ (2 * n) := by rw [hUnion]
        _ = (∫ p in D, (f p.1 p.2) ^ (2 * n)) + (∫ p in S \ D, (f p.1 p.2) ^ (2 * n)) :=
            MeasureTheory.setIntegral_union disjoint_sdiff_self_right
              ((measurableSet_Icc.prod measurableSet_Icc).diff
                (measurableSet_Icc.prod measurableSet_Icc))
              (hintS.mono_set hD_sub_S) (hintS.mono_set sdiff_subset)
    rw [hInt, mul_add]
  simp_rw [hsplit]
  simpa only [add_zero] using tendsto_local_integral.add tendsto_tail_integral

theorem main_proof : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => 3 * (144 : ℝ) ^ n / (19 * Real.pi * n)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim : Tendsto (fun n : ℕ =>
        (19 / (3 * Real.pi)) *
          ((n : ℝ) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), ∫ φ in (-Real.pi / 2)..(Real.pi / 2),
            (f θ φ) ^ (2 * n))) atTop (𝓝 ((19 / (3 * Real.pi)) * (3 * Real.pi / 19))) :=
      tendsto_n_mul_half_square.const_mul (19 / (3 * Real.pi))
    have h1 : (19 / (3 * Real.pi)) * (3 * Real.pi / 19) = 1 := by
      field_simp [Real.pi_ne_zero]
    rw [h1] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Pi.div_apply]
    rw [a_eq_half_square n]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h144 : (144 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [Real.pi_ne_zero, hn0, h144]
  · filter_upwards [eventually_ge_atTop 1] with n hn hzero
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h144 : (144 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hne : 3 * (144 : ℝ) ^ n / (19 * Real.pi * (n : ℝ)) ≠ 0 := by positivity
    exact hne hzero

end OMA.A329024Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a329024.main :=
  OMA.A329024Proof.main_proof
