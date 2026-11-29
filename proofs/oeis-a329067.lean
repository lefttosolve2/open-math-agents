import OMAStatements.S_oeis_a329067

/-!
# Proof of OEIS A329067 Asymptotics

We prove that the number `a n` of `2 * n`-step closed walks in `ℤ × ℤ` using the 20 steps
in `(oddUpTo5 ×ˢ oddUpTo5) \ (oddUpTo3 ×ˢ oddUpTo3)` satisfies
`a n ~ 400 ^ n / (17 * Real.pi * n)` as `n → ∞`.

The proof proceeds in four steps:
1. Express `walks k p` and hence `a n` as a 2D Fourier integral over `[-π, π]^2` of
   `(20 * f θ φ) ^ (2 * n)` by induction on `k`.
2. Use `π`-periodicity of `(f θ φ) ^ (2 * n)` in each variable to reduce to `[-π / 2, π / 2]^2`.
3. Bound `|f|` strictly below `1` away from `(0, 0)` on `[-π / 2, π / 2]^2`, and establish
   quadratic bounds near `(0, 0)`.
4. Rescale by `1 / √n` on `[-δ, δ]^2` and apply dominated convergence to obtain the 2D Gaussian
   integral `Real.pi / 17`.
-/

namespace OMA.A329067Proof

open OMA.S_oeis_a329067
open Filter MeasureTheory Set
open scoped Topology

/-- Normalized step-sum cosine polynomial. -/
noncomputable def f (θ φ : ℝ) : ℝ :=
  (Real.cos (5 * θ) * Real.cos (5 * φ) +
    Real.cos (5 * θ) * Real.cos (3 * φ) +
    Real.cos (5 * θ) * Real.cos φ +
    Real.cos (3 * θ) * Real.cos (5 * φ) +
    Real.cos θ * Real.cos (5 * φ)) / 5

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
    have hne : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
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

private lemma sum_oddUpTo5_exp (θ : ℝ) :
    ∑ u ∈ oddUpTo5, Complex.exp (Complex.I * (u : ℂ) * θ) =
      2 * (Complex.cos (5 * θ) + Complex.cos (3 * θ) + Complex.cos θ) := by
  have h1 : ∑ u ∈ oddUpTo5, Complex.exp (Complex.I * (u : ℂ) * θ) =
      Complex.exp (Complex.I * (-5 : ℂ) * θ) + Complex.exp (Complex.I * (-3 : ℂ) * θ) +
      Complex.exp (Complex.I * (-1 : ℂ) * θ) + Complex.exp (Complex.I * (1 : ℂ) * θ) +
      Complex.exp (Complex.I * (3 : ℂ) * θ) + Complex.exp (Complex.I * (5 : ℂ) * θ) := by
    simp only [oddUpTo5]
    repeat (rw [Finset.sum_insert (by decide)])
    rw [Finset.sum_singleton]
    push_cast
    ring
  rw [h1, complex_cos_eq_exp (5 * θ), complex_cos_eq_exp (3 * θ), complex_cos_eq_exp θ]
  have ha : Complex.I * (-5 : ℂ) * θ = -(Complex.I * (5 * θ)) := by ring
  have hb : Complex.I * (-3 : ℂ) * θ = -(Complex.I * (3 * θ)) := by ring
  have hc : Complex.I * (-1 : ℂ) * θ = -(Complex.I * θ) := by ring
  have hd : Complex.I * (1 : ℂ) * θ = Complex.I * θ := by ring
  have he : Complex.I * (3 : ℂ) * θ = Complex.I * (3 * θ) := by ring
  have hf : Complex.I * (5 : ℂ) * θ = Complex.I * (5 * θ) := by ring
  rw [ha, hb, hc, hd, he, hf]
  ring

private lemma sum_oddUpTo3_exp (θ : ℝ) :
    ∑ u ∈ oddUpTo3, Complex.exp (Complex.I * (u : ℂ) * θ) =
      2 * (Complex.cos (3 * θ) + Complex.cos θ) := by
  have h1 : ∑ u ∈ oddUpTo3, Complex.exp (Complex.I * (u : ℂ) * θ) =
      Complex.exp (Complex.I * (-3 : ℂ) * θ) + Complex.exp (Complex.I * (-1 : ℂ) * θ) +
      Complex.exp (Complex.I * (1 : ℂ) * θ) + Complex.exp (Complex.I * (3 : ℂ) * θ) := by
    simp only [oddUpTo3]
    repeat (rw [Finset.sum_insert (by decide)])
    rw [Finset.sum_singleton]
    push_cast
    ring
  rw [h1, complex_cos_eq_exp (3 * θ), complex_cos_eq_exp θ]
  have hb : Complex.I * (-3 : ℂ) * θ = -(Complex.I * (3 * θ)) := by ring
  have hc : Complex.I * (-1 : ℂ) * θ = -(Complex.I * θ) := by ring
  have hd : Complex.I * (1 : ℂ) * θ = Complex.I * θ := by ring
  have he : Complex.I * (3 : ℂ) * θ = Complex.I * (3 * θ) := by ring
  rw [hb, hc, hd, he]
  ring

private lemma sum_product_exp (A B : Finset ℤ) (θ φ : ℝ) :
    ∑ s ∈ A ×ˢ B, Complex.exp (Complex.I * ((s.1 : ℂ) * θ + (s.2 : ℂ) * φ)) =
      (∑ u ∈ A, Complex.exp (Complex.I * (u : ℂ) * θ)) *
      (∑ v ∈ B, Complex.exp (Complex.I * (v : ℂ) * φ)) := by
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Complex.exp_add]
  congr 1
  ring

private lemma sum_steps_exp (θ φ : ℝ) :
    ∑ s ∈ steps, Complex.exp (Complex.I * ((s.1 : ℂ) * θ + (s.2 : ℂ) * φ)) =
      ((20 * f θ φ : ℝ) : ℂ) := by
  have hsub : oddUpTo3 ×ˢ oddUpTo3 ⊆ oddUpTo5 ×ˢ oddUpTo5 := by decide
  have hsdiff := Finset.sum_sdiff hsub (f := fun s : ℤ × ℤ =>
    Complex.exp (Complex.I * ((s.1 : ℂ) * θ + (s.2 : ℂ) * φ)))
  have hsteps : steps = (oddUpTo5 ×ˢ oddUpTo5) \ (oddUpTo3 ×ˢ oddUpTo3) := rfl
  rw [← hsteps] at hsdiff
  have h5 := sum_product_exp oddUpTo5 oddUpTo5 θ φ
  have h3 := sum_product_exp oddUpTo3 oddUpTo3 θ φ
  rw [sum_oddUpTo5_exp, sum_oddUpTo5_exp] at h5
  rw [sum_oddUpTo3_exp, sum_oddUpTo3_exp] at h3
  have heq : ∑ s ∈ steps, Complex.exp (Complex.I * ((s.1 : ℂ) * θ + (s.2 : ℂ) * φ)) =
      2 * (Complex.cos (5 * θ) + Complex.cos (3 * θ) + Complex.cos θ) *
        (2 * (Complex.cos (5 * φ) + Complex.cos (3 * φ) + Complex.cos φ)) -
      2 * (Complex.cos (3 * θ) + Complex.cos θ) *
        (2 * (Complex.cos (3 * φ) + Complex.cos φ)) := by
    linear_combination hsdiff + h5 - h3
  rw [heq]
  unfold f
  push_cast
  ring

private lemma walks_fourier (k : ℕ) (p : ℤ × ℤ) :
    (walks k p : ℂ) * (4 * Real.pi ^ 2 : ℂ) =
      ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        ((20 * f θ φ : ℝ) : ℂ) ^ k *
          Complex.exp (-Complex.I * ((p.1 : ℂ) * θ + (p.2 : ℂ) * φ)) := by
  induction k generalizing p with
  | zero =>
    have hinner : ∀ θ : ℝ,
        ∫ φ in (-Real.pi)..Real.pi,
          ((20 * f θ φ : ℝ) : ℂ) ^ 0 *
            Complex.exp (-Complex.I * ((p.1 : ℂ) * θ + (p.2 : ℂ) * φ)) =
        Complex.exp (Complex.I * ((-p.1 : ℤ) : ℂ) * θ) *
          (if -p.2 = 0 then (2 * Real.pi : ℂ) else 0) := by
      intro θ
      have hrew : ∀ φ : ℝ,
          ((20 * f θ φ : ℝ) : ℂ) ^ 0 *
            Complex.exp (-Complex.I * ((p.1 : ℂ) * θ + (p.2 : ℂ) * φ)) =
          Complex.exp (Complex.I * ((-p.1 : ℤ) : ℂ) * θ) *
            Complex.exp (Complex.I * ((-p.2 : ℤ) : ℂ) * φ) := by
        intro φ
        rw [pow_zero, one_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_int]
    simp_rw [hinner]
    rw [intervalIntegral.integral_mul_const, integral_exp_I_mul_int]
    have hpair : (p = 0) ↔ (-p.1 = 0 ∧ -p.2 = 0) := by
      rw [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
      constructor <;> intro h <;> exact ⟨by omega, by omega⟩
    unfold walks
    by_cases h1 : -p.1 = 0 <;> by_cases h2 : -p.2 = 0 <;> simp [h1, h2, hpair]
    ring
  | succ k ih =>
    have hstep : ∀ θ φ : ℝ,
        ((20 * f θ φ : ℝ) : ℂ) ^ (k + 1) *
          Complex.exp (-Complex.I * ((p.1 : ℂ) * θ + (p.2 : ℂ) * φ)) =
        ∑ s ∈ steps, ((20 * f θ φ : ℝ) : ℂ) ^ k *
          Complex.exp (-Complex.I * (((p - s).1 : ℂ) * θ + ((p - s).2 : ℂ) * φ)) := by
      intro θ φ
      rw [pow_succ, ← sum_steps_exp θ φ, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [Prod.fst_sub, Prod.snd_sub]
      push_cast
      ring
    simp_rw [hstep]
    have hcont_fC : Continuous fun q : ℝ × ℝ => ((20 * f q.1 q.2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.mul continuous_f)
    have hinner : ∀ θ : ℝ,
        ∫ φ in (-Real.pi)..Real.pi,
          ∑ s ∈ steps, ((20 * f θ φ : ℝ) : ℂ) ^ k *
            Complex.exp (-Complex.I * (((p - s).1 : ℂ) * θ + ((p - s).2 : ℂ) * φ)) =
        ∑ s ∈ steps, ∫ φ in (-Real.pi)..Real.pi,
          ((20 * f θ φ : ℝ) : ℂ) ^ k *
            Complex.exp (-Complex.I * (((p - s).1 : ℂ) * θ + ((p - s).2 : ℂ) * φ)) := by
      intro θ
      rw [intervalIntegral.integral_finsetSum]
      intro s _
      have hc : Continuous fun φ : ℝ =>
          ((20 * f θ φ : ℝ) : ℂ) ^ k *
            Complex.exp (-Complex.I * (((p - s).1 : ℂ) * θ + ((p - s).2 : ℂ) * φ)) := by
        have h1 : Continuous fun φ : ℝ => ((20 * f θ φ : ℝ) : ℂ) ^ k :=
          (hcont_fC.comp (continuous_const.prodMk continuous_id)).pow k
        have h2 : Continuous fun φ : ℝ =>
            Complex.exp (-Complex.I * (((p - s).1 : ℂ) * θ + ((p - s).2 : ℂ) * φ)) := by
          fun_prop
        exact h1.mul h2
      exact hc.intervalIntegrable _ _
    simp_rw [hinner]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [← ih]
      rw [walks]
      push_cast
      rw [Finset.sum_mul]
    · intro s _
      have hc2 : Continuous fun q : ℝ × ℝ =>
          ((20 * f q.1 q.2 : ℝ) : ℂ) ^ k *
            Complex.exp (-Complex.I * (((p - s).1 : ℂ) * q.1 + ((p - s).2 : ℂ) * q.2)) := by
        have h1 : Continuous fun q : ℝ × ℝ => ((20 * f q.1 q.2 : ℝ) : ℂ) ^ k :=
          hcont_fC.pow k
        have h2 : Continuous fun q : ℝ × ℝ =>
            Complex.exp (-Complex.I * (((p - s).1 : ℂ) * q.1 + ((p - s).2 : ℂ) * q.2)) := by
          fun_prop
        exact h1.mul h2
      have hparam : Continuous fun θ : ℝ =>
          ∫ φ in (-Real.pi)..Real.pi,
            ((20 * f θ φ : ℝ) : ℂ) ^ k *
              Complex.exp (-Complex.I * (((p - s).1 : ℂ) * θ + ((p - s).2 : ℂ) * φ)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2 _ _
      exact hparam.intervalIntegrable _ _

private lemma fourier_repr (n : ℕ) :
    (a n : ℝ) * (4 * Real.pi ^ 2) =
      (400 : ℝ) ^ n *
        ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, (f θ φ) ^ (2 * n) := by
  have hC := walks_fourier (2 * n) 0
  simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_mul, add_zero, mul_zero,
    Complex.exp_zero, mul_one] at hC
  have hRHS : (∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
      ((20 * f θ φ : ℝ) : ℂ) ^ (2 * n)) =
      (((400 : ℝ) ^ n * ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        (f θ φ) ^ (2 * n) : ℝ) : ℂ) := by
    have hpow2 : ∀ θ φ : ℝ, ((20 * f θ φ : ℝ) : ℂ) ^ (2 * n) =
        ((((400 : ℝ) ^ n * (f θ φ) ^ (2 * n)) : ℝ) : ℂ) := by
      intro θ φ
      push_cast
      rw [mul_pow, pow_mul]
      norm_num
    simp_rw [hpow2, intervalIntegral.integral_ofReal]
    congr 1
    simp_rw [intervalIntegral.integral_const_mul]
  have hC' : (((a n : ℝ) * (4 * Real.pi ^ 2) : ℝ) : ℂ) =
      (((400 : ℝ) ^ n * ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        (f θ φ) ^ (2 * n) : ℝ) : ℂ) := by
    unfold a
    rw [← hRHS, ← hC]
    push_cast
    rfl
  exact Complex.ofReal_injective hC'

/-! ### Step 2: Periodicity reduction to `[-π / 2, π / 2]^2` -/

private lemma f_add_pi_left (θ φ : ℝ) : f (θ + Real.pi) φ = -f θ φ := by
  unfold f
  have h5 : 5 * (θ + Real.pi) = (5 * θ + Real.pi + 2 * Real.pi) + 2 * Real.pi := by ring
  have h3 : 3 * (θ + Real.pi) = 3 * θ + Real.pi + 2 * Real.pi := by ring
  rw [h5, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_add_pi,
      h3, Real.cos_add_two_pi, Real.cos_add_pi, Real.cos_add_pi]
  ring

private lemma f_add_pi_right (θ φ : ℝ) : f θ (φ + Real.pi) = -f θ φ := by
  unfold f
  have h5 : 5 * (φ + Real.pi) = (5 * φ + Real.pi + 2 * Real.pi) + 2 * Real.pi := by ring
  have h3 : 3 * (φ + Real.pi) = 3 * φ + Real.pi + 2 * Real.pi := by ring
  rw [h5, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_add_pi,
      h3, Real.cos_add_two_pi, Real.cos_add_pi, Real.cos_add_pi]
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
    (a n : ℝ) = (400 : ℝ) ^ n / Real.pi ^ 2 *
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
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  have h1 : |Real.cos (5 * θ) * Real.cos (5 * φ)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : |Real.cos (5 * θ) * Real.cos (3 * φ)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have h3 : |Real.cos (5 * θ) * Real.cos φ| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have h4 : |Real.cos (3 * θ) * Real.cos (5 * φ)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have h5 : |Real.cos θ * Real.cos (5 * φ)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have htri : |Real.cos (5 * θ) * Real.cos (5 * φ) +
      Real.cos (5 * θ) * Real.cos (3 * φ) +
      Real.cos (5 * θ) * Real.cos φ +
      Real.cos (3 * θ) * Real.cos (5 * φ) +
      Real.cos θ * Real.cos (5 * φ)| ≤
      |Real.cos (5 * θ) * Real.cos (5 * φ)| +
      |Real.cos (5 * θ) * Real.cos (3 * φ)| +
      |Real.cos (5 * θ) * Real.cos φ| +
      |Real.cos (3 * θ) * Real.cos (5 * φ)| +
      |Real.cos θ * Real.cos (5 * φ)| := by
    have t1 := abs_add_le
      (Real.cos (5 * θ) * Real.cos (5 * φ) + Real.cos (5 * θ) * Real.cos (3 * φ) +
        Real.cos (5 * θ) * Real.cos φ + Real.cos (3 * θ) * Real.cos (5 * φ))
      (Real.cos θ * Real.cos (5 * φ))
    have t2 := abs_add_le
      (Real.cos (5 * θ) * Real.cos (5 * φ) + Real.cos (5 * θ) * Real.cos (3 * φ) +
        Real.cos (5 * θ) * Real.cos φ)
      (Real.cos (3 * θ) * Real.cos (5 * φ))
    have t3 := abs_add_le
      (Real.cos (5 * θ) * Real.cos (5 * φ) + Real.cos (5 * θ) * Real.cos (3 * φ))
      (Real.cos (5 * θ) * Real.cos φ)
    have t4 := abs_add_le
      (Real.cos (5 * θ) * Real.cos (5 * φ))
      (Real.cos (5 * θ) * Real.cos (3 * φ))
    linarith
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
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at heq
  have hsum : |Real.cos (5 * θ) * Real.cos (5 * φ) +
      Real.cos (5 * θ) * Real.cos (3 * φ) +
      Real.cos (5 * θ) * Real.cos φ +
      Real.cos (3 * θ) * Real.cos (5 * φ) +
      Real.cos θ * Real.cos (5 * φ)| = 5 := by linarith
  have h1 : |Real.cos (5 * θ) * Real.cos (5 * φ)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : |Real.cos (5 * θ) * Real.cos (3 * φ)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have h3 : |Real.cos (5 * θ) * Real.cos φ| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have h4 : |Real.cos (3 * θ) * Real.cos (5 * φ)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have h5 : |Real.cos θ * Real.cos (5 * φ)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have htri : |Real.cos (5 * θ) * Real.cos (5 * φ) +
      Real.cos (5 * θ) * Real.cos (3 * φ) +
      Real.cos (5 * θ) * Real.cos φ +
      Real.cos (3 * θ) * Real.cos (5 * φ) +
      Real.cos θ * Real.cos (5 * φ)| ≤
      |Real.cos (5 * θ) * Real.cos (5 * φ)| +
      |Real.cos (5 * θ) * Real.cos (3 * φ)| +
      |Real.cos (5 * θ) * Real.cos φ| +
      |Real.cos (3 * θ) * Real.cos (5 * φ)| +
      |Real.cos θ * Real.cos (5 * φ)| := by
    have t1 := abs_add_le
      (Real.cos (5 * θ) * Real.cos (5 * φ) + Real.cos (5 * θ) * Real.cos (3 * φ) +
        Real.cos (5 * θ) * Real.cos φ + Real.cos (3 * θ) * Real.cos (5 * φ))
      (Real.cos θ * Real.cos (5 * φ))
    have t2 := abs_add_le
      (Real.cos (5 * θ) * Real.cos (5 * φ) + Real.cos (5 * θ) * Real.cos (3 * φ) +
        Real.cos (5 * θ) * Real.cos φ)
      (Real.cos (3 * θ) * Real.cos (5 * φ))
    have t3 := abs_add_le
      (Real.cos (5 * θ) * Real.cos (5 * φ) + Real.cos (5 * θ) * Real.cos (3 * φ))
      (Real.cos (5 * θ) * Real.cos φ)
    have t4 := abs_add_le
      (Real.cos (5 * θ) * Real.cos (5 * φ))
      (Real.cos (5 * θ) * Real.cos (3 * φ))
    linarith
  have h3eq : |Real.cos (5 * θ)| * |Real.cos φ| = 1 := by
    rw [← abs_mul]; linarith
  have h5eq : |Real.cos θ| * |Real.cos (5 * φ)| = 1 := by
    rw [← abs_mul]; linarith
  have hcθ : |Real.cos θ| = 1 := by
    nlinarith [Real.abs_cos_le_one θ, Real.abs_cos_le_one (5 * φ),
               abs_nonneg (Real.cos θ), abs_nonneg (Real.cos (5 * φ))]
  have hcφ : |Real.cos φ| = 1 := by
    nlinarith [Real.abs_cos_le_one (5 * θ), Real.abs_cos_le_one φ,
               abs_nonneg (Real.cos (5 * θ)), abs_nonneg (Real.cos φ)]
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
private noncomputable def δ : ℝ := 1 / 20

private lemma δ_pos : 0 < δ := by unfold δ; norm_num

private lemma δ_lt_half_pi : δ < Real.pi / 2 := by
  unfold δ; linarith [Real.pi_gt_three]

private lemma f_local_bounds {θ φ : ℝ} (hθ : |θ| ≤ δ) (hφ : |φ| ≤ δ) :
    1 - 17 / 2 * (θ ^ 2 + φ ^ 2) ≤ f θ φ ∧
      f θ φ ≤ 1 - 17 / 2 * (θ ^ 2 + φ ^ 2) + 625 * (θ ^ 2 + φ ^ 2) ^ 2 := by
  have hθ1 : |θ| ≤ 1 := by unfold δ at hθ; linarith
  have hφ1 : |φ| ≤ 1 := by unfold δ at hφ; linarith
  have h3θ : |3 * θ| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; unfold δ at hθ; linarith
  have h3φ : |3 * φ| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; unfold δ at hφ; linarith
  have h5θ : |5 * θ| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; unfold δ at hθ; linarith
  have h5φ : |5 * φ| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; unfold δ at hφ; linarith
  have h1 := cos_mul_cos_bounds h5θ h5φ
  have h2 := cos_mul_cos_bounds h5θ h3φ
  have h3 := cos_mul_cos_bounds h5θ hφ1
  have h4 := cos_mul_cos_bounds h3θ h5φ
  have h5 := cos_mul_cos_bounds hθ1 h5φ
  unfold f
  constructor
  · linarith
  · have hq1 : ((5 * θ) ^ 2 + (5 * φ) ^ 2) ^ 2 = 625 * (θ ^ 2 + φ ^ 2) ^ 2 := by ring
    have hq2 : ((5 * θ) ^ 2 + (3 * φ) ^ 2) ^ 2 ≤ 625 * (θ ^ 2 + φ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg θ, sq_nonneg φ]
    have hq3 : ((5 * θ) ^ 2 + φ ^ 2) ^ 2 ≤ 625 * (θ ^ 2 + φ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg θ, sq_nonneg φ]
    have hq4 : ((3 * θ) ^ 2 + (5 * φ) ^ 2) ^ 2 ≤ 625 * (θ ^ 2 + φ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg θ, sq_nonneg φ]
    have hq5 : (θ ^ 2 + (5 * φ) ^ 2) ^ 2 ≤ 625 * (θ ^ 2 + φ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg θ, sq_nonneg φ]
    linarith

private lemma f_nonneg_and_le_exp {θ φ : ℝ} (hθ : |θ| ≤ δ) (hφ : |φ| ≤ δ) :
    0 ≤ f θ φ ∧ f θ φ ≤ Real.exp (-(θ ^ 2 + φ ^ 2)) := by
  have hloc := f_local_bounds hθ hφ
  have hr2 : θ ^ 2 + φ ^ 2 ≤ 1 / 200 := by
    unfold δ at hθ hφ
    have h1 : θ ^ 2 ≤ 1 / 400 := by nlinarith [sq_abs θ, abs_nonneg θ]
    have h2 : φ ^ 2 ≤ 1 / 400 := by nlinarith [sq_abs φ, abs_nonneg φ]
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
      atTop (𝓝 (Real.exp (-17 * (u ^ 2 + v ^ 2)))) := by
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
      atTop (𝓝 (-17 * (u ^ 2 + v ^ 2))) := by
    have hlo_lim : Tendsto (fun n : ℕ => -17 * (u ^ 2 + v ^ 2) /
        f (u / Real.sqrt n) (v / Real.sqrt n)) atTop (𝓝 (-17 * (u ^ 2 + v ^ 2))) := by
      have h := (tendsto_const_nhds (x := -17 * (u ^ 2 + v ^ 2))).div hx_tendsto one_ne_zero
      rw [div_one] at h
      exact h.congr fun _ => rfl
    have hhi_lim : Tendsto (fun n : ℕ => -17 * (u ^ 2 + v ^ 2) +
        1250 * (u ^ 2 + v ^ 2) ^ 2 / (n : ℝ)) atTop (𝓝 (-17 * (u ^ 2 + v ^ 2))) := by
      have h0 : Tendsto (fun n : ℕ => 1250 * (u ^ 2 + v ^ 2) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [add_zero] using (tendsto_const_nhds (x := -17 * (u ^ 2 + v ^ 2))).add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [hev_u, hev_v, hev_pos] with n hu hv hn
      have hloc := f_local_bounds hu hv
      have hsq : (u / Real.sqrt n) ^ 2 + (v / Real.sqrt n) ^ 2 = (u ^ 2 + v ^ 2) / (n : ℝ) := by
        rw [div_pow, div_pow, Real.sq_sqrt hn.le, ← add_div]
      rw [hsq] at hloc
      have hfx_pos : 0 < f (u / Real.sqrt n) (v / Real.sqrt n) := by
        have hr2 : (u / Real.sqrt n) ^ 2 + (v / Real.sqrt n) ^ 2 ≤ 1 / 200 := by
          unfold δ at hu hv
          have h1 : (u / Real.sqrt n) ^ 2 ≤ 1 / 400 := by
            nlinarith [sq_abs (u / Real.sqrt n), abs_nonneg (u / Real.sqrt n)]
          have h2 : (v / Real.sqrt n) ^ 2 ≤ 1 / 400 := by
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
      have h2 : -17 * (u ^ 2 + v ^ 2) ≤
          (2 * (n : ℝ)) * (f (u / Real.sqrt n) (v / Real.sqrt n) - 1) := by
        have : (2 * (n : ℝ)) * (-(17 / 2) * ((u ^ 2 + v ^ 2) / (n : ℝ))) =
            -17 * (u ^ 2 + v ^ 2) := by
          field_simp [hn.ne']
        nlinarith [hloc.1]
      calc -17 * (u ^ 2 + v ^ 2) / f (u / Real.sqrt n) (v / Real.sqrt n)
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
        have hr2 : (u / Real.sqrt n) ^ 2 + (v / Real.sqrt n) ^ 2 ≤ 1 / 200 := by
          unfold δ at hu hv
          have h1 : (u / Real.sqrt n) ^ 2 ≤ 1 / 400 := by
            nlinarith [sq_abs (u / Real.sqrt n), abs_nonneg (u / Real.sqrt n)]
          have h2 : (v / Real.sqrt n) ^ 2 ≤ 1 / 400 := by
            nlinarith [sq_abs (v / Real.sqrt n), abs_nonneg (v / Real.sqrt n)]
          linarith
        rw [hsq] at hr2
        linarith [hloc.1]
      have hlog_hi : Real.log (f (u / Real.sqrt n) (v / Real.sqrt n)) ≤
          f (u / Real.sqrt n) (v / Real.sqrt n) - 1 :=
        Real.log_le_sub_one_of_pos hfx_pos
      have h3 : (2 * (n : ℝ)) * (-(17 / 2) * ((u ^ 2 + v ^ 2) / (n : ℝ)) +
          625 * ((u ^ 2 + v ^ 2) / (n : ℝ)) ^ 2) =
          -17 * (u ^ 2 + v ^ 2) + 1250 * (u ^ 2 + v ^ 2) ^ 2 / (n : ℝ) := by
        field_simp [hn.ne']
        ring
      calc (2 * (n : ℝ)) * Real.log (f (u / Real.sqrt n) (v / Real.sqrt n))
          ≤ (2 * (n : ℝ)) * (f (u / Real.sqrt n) (v / Real.sqrt n) - 1) :=
            mul_le_mul_of_nonneg_left hlog_hi (by linarith)
        _ ≤ (2 * (n : ℝ)) * (-(17 / 2) * ((u ^ 2 + v ^ 2) / (n : ℝ)) +
              625 * ((u ^ 2 + v ^ 2) / (n : ℝ)) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            linarith [hloc.2]
        _ = -17 * (u ^ 2 + v ^ 2) + 1250 * (u ^ 2 + v ^ 2) ^ 2 / (n : ℝ) := h3
  have hexp_lim := Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp_lim.congr' ?_
  filter_upwards [hev_u, hev_v, hev_pos] with n hu hv hn
  have hloc := f_local_bounds hu hv
  have hfx_pos : 0 < f (u / Real.sqrt n) (v / Real.sqrt n) := by
    have hr2 : (u / Real.sqrt n) ^ 2 + (v / Real.sqrt n) ^ 2 ≤ 1 / 200 := by
      unfold δ at hu hv
      have h1 : (u / Real.sqrt n) ^ 2 ≤ 1 / 400 := by
        nlinarith [sq_abs (u / Real.sqrt n), abs_nonneg (u / Real.sqrt n)]
      have h2 : (v / Real.sqrt n) ^ 2 ≤ 1 / 400 := by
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
      atTop (𝓝 (Real.pi / 17)) := by
  let F : ℕ → ℝ × ℝ → ℝ := fun n p =>
    (Icc (-δ * Real.sqrt n) (δ * Real.sqrt n) ×ˢ Icc (-δ * Real.sqrt n) (δ * Real.sqrt n)).indicator
      (fun q => (f (q.1 / Real.sqrt n) (q.2 / Real.sqrt n)) ^ (2 * n)) p
  let bound : ℝ × ℝ → ℝ := fun p => Real.exp (-2 * (p.1 ^ 2 + p.2 ^ 2))
  let lim : ℝ × ℝ → ℝ := fun p => Real.exp (-17 * (p.1 ^ 2 + p.2 ^ 2))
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
  have hgauss : ∫ p : ℝ × ℝ, lim p = Real.pi / 17 := by
    have hsplit : (fun p : ℝ × ℝ => lim p) =
        fun p : ℝ × ℝ => Real.exp (-17 * p.1 ^ 2) * Real.exp (-17 * p.2 ^ 2) := by
      ext p
      simp only [lim, ← Real.exp_add]
      congr 1
      ring
    rw [hsplit, Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (fun u : ℝ => Real.exp (-17 * u ^ 2))
        (fun v : ℝ => Real.exp (-17 * v ^ 2))]
    rw [integral_gaussian (17 : ℝ)]
    rw [Real.mul_self_sqrt (by positivity)]
  rw [hgauss] at hdct
  exact hdct.congr' (heq.mono fun n hn => hn.symm)

private lemma tendsto_n_mul_half_square :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), ∫ φ in (-Real.pi / 2)..(Real.pi / 2),
        (f θ φ) ^ (2 * n)) atTop (𝓝 (Real.pi / 17)) := by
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
    (fun n : ℕ => (400 : ℝ) ^ n / (17 * Real.pi * n)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim : Tendsto (fun n : ℕ =>
        (17 / Real.pi) *
          ((n : ℝ) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), ∫ φ in (-Real.pi / 2)..(Real.pi / 2),
            (f θ φ) ^ (2 * n))) atTop (𝓝 ((17 / Real.pi) * (Real.pi / 17))) :=
      tendsto_n_mul_half_square.const_mul (17 / Real.pi)
    have h1 : (17 / Real.pi) * (Real.pi / 17) = 1 := by
      field_simp [Real.pi_ne_zero]
    rw [h1] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Pi.div_apply]
    rw [a_eq_half_square n]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h400 : (400 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [Real.pi_ne_zero, hn0, h400]
  · filter_upwards [eventually_ge_atTop 1] with n hn hzero
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h400 : (400 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hne : (400 : ℝ) ^ n / (17 * Real.pi * (n : ℝ)) ≠ 0 := by positivity
    exact hne hzero

end OMA.A329067Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a329067.main :=
  OMA.A329067Proof.main_proof
