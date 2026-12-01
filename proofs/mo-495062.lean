import OMAStatements.S_mo_495062
import Mathlib

namespace OMA.G495062
open MeasureTheory ProbabilityTheory Polynomial

noncomputable def φ (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

theorem φ_eq (x : ℝ) : φ x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  unfold φ
  rw [gaussianPDFReal_def]
  simp [neg_div]

theorem φ_hasDeriv (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  have h : φ = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := funext φ_eq
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).neg
    refine this.congr_deriv ?_
    simpa using this
  have := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [← h] at this
  refine this.congr_deriv ?_
  rw [φ_eq]; ring

theorem int_mono (k : ℕ) : Integrable (fun x : ℝ => x ^ k * φ x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (k : ℝ))
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have h2 := h.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [φ_eq, Real.rpow_natCast]
  have : -(1 / 2) * x ^ 2 = -(x ^ 2 / 2) := by ring
  rw [this]; ring

theorem int_poly (P : ℝ[X]) : Integrable (fun x : ℝ => P.eval x * φ x) := by
  have : (fun x : ℝ => P.eval x * φ x) = fun x => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (x ^ i * φ x) := by
    funext x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  exact integrable_finsetSum _ fun i _ => (int_mono i).const_mul _

theorem stein_leb (P : ℝ[X]) : ∫ x, P.eval x * φ x * x = ∫ x, (derivative P).eval x * φ x := by
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x => P.eval x)
    (u' := fun x => (derivative P).eval x) (v := φ) (v' := fun x => -x * φ x)
    (fun x _ => P.hasDerivAt x) (fun x _ => φ_hasDeriv x) ?_ ?_ ?_
  · have e1 : ∫ x, P.eval x * (-x * φ x) = - ∫ x, P.eval x * φ x * x := by
      rw [← integral_neg]; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_); simp only; ring
    rw [e1] at key
    have : ∫ x, (derivative P).eval x * φ x = ∫ x, ((derivative P).eval x) * φ x := rfl
    linarith
  · have h := int_poly (-(P * X))
    refine Integrable.congr h (Filter.Eventually.of_forall fun x => ?_)
    simp only [eval_neg, eval_mul, eval_X, Pi.mul_apply]
    ring
  · exact int_poly _
  · exact int_poly _


theorem hermite_deriv (n : ℕ) :
    derivative (hermite (n + 1)) = ((n : ℤ[X]) + 1) * hermite n := by
  induction n with
  | zero => simp [hermite_zero]
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, ih, derivative_mul]
    have h2 := hermite_succ n
    simp only [derivative_add, derivative_natCast, derivative_one, zero_add, zero_mul]
    push_cast
    linear_combination (-((n : ℤ[X]) + 1)) * h2


/-- Hermite polynomial over the reals, evaluated at sigma times the variable. -/
noncomputable def Q (σ : ℝ) (n : ℕ) : ℝ[X] :=
  ((hermite n).map (Int.castRingHom ℝ)).comp (C σ * X)

theorem Q_eval (σ : ℝ) (n : ℕ) (x : ℝ) : (Q σ n).eval x = aeval (σ * x) (hermite n) := by
  unfold Q
  rw [eval_comp, eval_mul, eval_C, eval_X, eval_map, Polynomial.aeval_def]
  rfl

theorem Q_zero (σ : ℝ) : Q σ 0 = 1 := by simp [Q, hermite_zero]

theorem Q_succ (σ : ℝ) (a : ℕ) :
    Q σ (a + 1) = C σ * X * Q σ a - (a : ℝ) • Q σ (a - 1) := by
  rcases a with _ | a
  · simp [Q, hermite_one, Q_zero]
  · have h := hermite_deriv a
    have h2 := hermite_succ (a + 1)
    have h3 : hermite (a + 2) = X * hermite (a + 1) - ((a : ℤ[X]) + 1) * hermite a := by
      rw [h2, h]
    unfold Q
    rw [h3]
    simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.sub_comp, Polynomial.mul_comp]
    rw [Polynomial.smul_eq_C_mul]
    simp


theorem Q_deriv (σ : ℝ) (a : ℕ) :
    derivative (Q σ a) = C (σ * a) * Q σ (a - 1) := by
  rcases a with _ | a
  · simp [Q_zero]
  · have h := hermite_deriv a
    unfold Q
    rw [derivative_comp, Polynomial.derivative_map, h]
    simp only [derivative_mul, derivative_C, derivative_X, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_natCast, Polynomial.map_one, Nat.add_sub_cancel]
    rw [Polynomial.mul_comp]
    simp [Polynomial.add_comp, C_mul]
    ring

noncomputable def E (P : ℝ[X]) : ℝ := ∫ x, P.eval x * φ x

theorem E_add (P R : ℝ[X]) : E (P + R) = E P + E R := by
  unfold E
  rw [← integral_add (int_poly P) (int_poly R)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [eval_add]; ring

theorem E_sub (P R : ℝ[X]) : E (P - R) = E P - E R := by
  unfold E
  rw [← integral_sub (int_poly P) (int_poly R)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [eval_sub]; ring

theorem E_C_mul (c : ℝ) (P : ℝ[X]) : E (C c * P) = c * E P := by
  unfold E
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [eval_mul, eval_C]; ring

theorem E_stein (P : ℝ[X]) : E (P * X) = E (derivative P) := by
  unfold E
  rw [← stein_leb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [eval_mul, eval_X]; ring

noncomputable def M (σ : ℝ) (a b : ℕ) : ℝ := E (Q σ a * Q σ b)

theorem M_comm (σ : ℝ) (a b : ℕ) : M σ a b = M σ b a := by
  unfold M; rw [mul_comm]

theorem M_rec (σ : ℝ) (a b : ℕ) :
    M σ (a + 1) b = (σ ^ 2 - 1) * a * M σ (a - 1) b + σ ^ 2 * b * M σ a (b - 1) := by
  have h1 : Q σ (a + 1) * Q σ b = C σ * ((Q σ a * Q σ b) * X) - C (a : ℝ) * (Q σ (a - 1) * Q σ b) := by
    rw [Q_succ, Polynomial.smul_eq_C_mul]; ring
  unfold M
  rw [h1, E_sub, E_C_mul, E_C_mul, E_stein, derivative_mul, Q_deriv, Q_deriv, E_add]
  have e1 : C (σ * a) * Q σ (a - 1) * Q σ b = C (σ * a) * (Q σ (a - 1) * Q σ b) := by ring
  have e2 : Q σ a * (C (σ * b) * Q σ (b - 1)) = C (σ * b) * (Q σ a * Q σ (b - 1)) := by ring
  rw [e1, e2, E_C_mul, E_C_mul]
  ring


noncomputable def f (n : ℕ) : ℝ := Real.sqrt (n.factorial : ℝ)

theorem f_sq (n : ℕ) : f n ^ 2 = (n.factorial : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)

theorem f_nonneg (n : ℕ) : 0 ≤ f n := Real.sqrt_nonneg _

theorem f_t1 (c : ℕ) : ((c : ℝ) + 1) * f c ≤ f (c + 2) := by
  have h2 : f (c + 2) ^ 2 = ((c : ℝ) + 2) * (((c : ℝ) + 1) * (c.factorial : ℝ)) := by
    rw [f_sq]; push_cast [Nat.factorial_succ]; ring
  have h0 := f_nonneg (c + 2)
  have h1 := f_sq c
  have h3 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h4 := f_nonneg c
  refine (pow_le_pow_iff_left₀ (by positivity) h0 (two_ne_zero)).1 ?_
  rw [h2, mul_pow, h1]
  nlinarith [Nat.cast_nonneg (α := ℝ) c.factorial, mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) c.factorial)]

theorem f_t2 (a d : ℕ) (h : d ≤ a) :
    ((d : ℝ) + 1) * (f d * f a) ≤ f (d + 1) * f (a + 1) := by
  have h2 : (f (d + 1) * f (a + 1)) ^ 2 = ((d : ℝ) + 1) * ((a : ℝ) + 1) * ((d.factorial : ℝ) * a.factorial) := by
    rw [mul_pow, f_sq, f_sq]; push_cast [Nat.factorial_succ]; ring
  have h0 : 0 ≤ f (d + 1) * f (a + 1) := mul_nonneg (f_nonneg _) (f_nonneg _)
  have hda : (d : ℝ) ≤ a := by exact_mod_cast h
  have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine (pow_le_pow_iff_left₀ (by have := f_nonneg d; have := f_nonneg a; positivity) h0 (two_ne_zero)).1 ?_
  rw [h2, mul_pow, mul_pow, f_sq, f_sq]
  have hf : (0 : ℝ) ≤ (d.factorial : ℝ) * a.factorial := by positivity
  nlinarith [mul_nonneg hf (mul_nonneg (by linarith : (0 : ℝ) ≤ d + 1) (by linarith : (0 : ℝ) ≤ (a - d : ℝ)))]

theorem M_zero (σ : ℝ) : M σ 0 0 = 1 := by
  unfold M E
  rw [Q_zero]
  simp only [one_mul, eval_one]
  have := integral_gaussianPDFReal_eq_one 0 (v := 1) one_ne_zero
  simpa [φ] using this

theorem M_bound (σ : ℝ) (hσ : 1 < σ) : ∀ s a b : ℕ, a + b = s →
    0 ≤ M σ a b ∧ M σ a b ≤ (2 * σ) ^ s * (f a * f b) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    have hσ0 : 0 < σ := by linarith
    have step : ∀ a' b : ℕ, a' + 1 + b = s → b ≤ a' + 1 →
        0 ≤ M σ (a' + 1) b ∧ M σ (a' + 1) b ≤ (2 * σ) ^ s * (f (a' + 1) * f b) := by
      intro a' b hs hb
      have i1 := ih (a' - 1 + b) (by omega) (a' - 1) b rfl
      have i2 := ih (a' + (b - 1)) (by omega) a' (b - 1) rfl
      rw [M_rec]
      have hs2 : (0 : ℝ) ≤ σ ^ 2 - 1 := by nlinarith
      have hA : (0 : ℝ) < (2 * σ) ^ s := by positivity
      refine ⟨?_, ?_⟩
      · have := i1.1; have := i2.1
        have : (0 : ℝ) ≤ (a' : ℝ) := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
        positivity
      · have R0 : 0 ≤ (2 * σ) ^ s * (f (a' + 1) * f b) := by
          have := f_nonneg (a' + 1); have := f_nonneg b; positivity
        have t1 : (σ ^ 2 - 1) * a' * M σ (a' - 1) b ≤ (σ ^ 2 - 1) / (4 * σ ^ 2) * ((2 * σ) ^ s * (f (a' + 1) * f b)) := by
          rcases a' with _ | c
          · simp only [Nat.cast_zero, mul_zero, zero_mul]
            positivity
          · have hM := i1.2
            simp only [Nat.add_sub_cancel] at hM
            have hsc : s = c + b + 2 := by omega
            have hfc := f_t1 c
            have hpow : (2 * σ) ^ s = (2 * σ) ^ (c + b) * (4 * σ ^ 2) := by
              rw [hsc, pow_add]; ring
            have hMb := i1.1
            have hcc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
            have hP : 0 < (2 * σ) ^ (c + b) := by positivity
            have hfb := f_nonneg b
            have hfc0 := f_nonneg c
            push_cast
            rw [hpow]
            calc (σ ^ 2 - 1) * ((c : ℝ) + 1) * M σ c b
                ≤ (σ ^ 2 - 1) * ((c : ℝ) + 1) * ((2 * σ) ^ (c + b) * (f c * f b)) := by
                  apply mul_le_mul_of_nonneg_left hM
                  positivity
              _ ≤ (σ ^ 2 - 1) * ((2 * σ) ^ (c + b) * (f (c + 2) * f b)) := by
                  have : ((c : ℝ) + 1) * ((2 * σ) ^ (c + b) * (f c * f b)) ≤ (2 * σ) ^ (c + b) * (f (c + 2) * f b) := by
                    have := mul_le_mul_of_nonneg_right hfc (mul_nonneg hP.le hfb)
                    nlinarith
                  nlinarith [mul_le_mul_of_nonneg_left this hs2]
              _ = (σ ^ 2 - 1) / (4 * σ ^ 2) * ((2 * σ) ^ (c + b) * (4 * σ ^ 2) * (f (c + 1 + 1) * f b)) := by
                  field_simp
        have t2 : σ ^ 2 * b * M σ a' (b - 1) ≤ (1 / 4) * ((2 * σ) ^ s * (f (a' + 1) * f b)) := by
          rcases b with _ | d
          · simp only [Nat.cast_zero, mul_zero, zero_mul]
            positivity
          · have hM := i2.2
            simp only [Nat.add_sub_cancel] at hM
            have hsc : s = a' + d + 2 := by omega
            have hfc := f_t2 a' d (by omega)
            have hpow : (2 * σ) ^ s = (2 * σ) ^ (a' + d) * (4 * σ ^ 2) := by
              rw [hsc, pow_add]; ring
            have hP : 0 < (2 * σ) ^ (a' + d) := by positivity
            have hdd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
            push_cast
            rw [hpow]
            calc σ ^ 2 * ((d : ℝ) + 1) * M σ a' d
                ≤ σ ^ 2 * ((d : ℝ) + 1) * ((2 * σ) ^ (a' + d) * (f a' * f d)) := by
                  apply mul_le_mul_of_nonneg_left hM
                  positivity
              _ = σ ^ 2 * ((2 * σ) ^ (a' + d) * (((d : ℝ) + 1) * (f d * f a'))) := by ring
              _ ≤ σ ^ 2 * ((2 * σ) ^ (a' + d) * (f (d + 1) * f (a' + 1))) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact mul_le_mul_of_nonneg_left hfc hP.le
              _ = (1 / 4) * ((2 * σ) ^ (a' + d) * (4 * σ ^ 2) * (f (a' + 1) * f (d + 1))) := by
                  ring
        have hfin : (σ ^ 2 - 1) / (4 * σ ^ 2) + 1 / 4 ≤ 1 := by
          rw [div_add_div _ _ (by positivity) (by norm_num), div_le_one (by positivity)]
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hfin R0]
    intro a b hab
    rcases le_total b a with h | h
    · rcases a with _ | a'
      · have hb : b = 0 := by omega
        subst hb
        have hs0 : s = 0 := by omega
        subst hs0
        refine ⟨by rw [M_zero]; norm_num, ?_⟩
        rw [M_zero]
        simp [f]
      · exact step a' b (by omega) h
    · rcases b with _ | b'
      · have ha : a = 0 := by omega
        subst ha
        have hs0 : s = 0 := by omega
        subst hs0
        refine ⟨by rw [M_zero]; norm_num, ?_⟩
        rw [M_zero]
        simp [f]
      · have := step b' a (by omega) h
        rw [M_comm, mul_comm (f a)]
        exact this


theorem key_ineq (y t q : ℝ) (hy : 0 ≤ y) (ht : 0 < t) (hq0 : 0 < q) (hq1 : q < 1) :
    y ^ q ≤ t ^ q * (q * (y / t) + (1 - q)) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := q) (w₂ := 1 - q) (p₁ := y / t) (p₂ := 1)
    hq0.le (by linarith) (by positivity) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at h
  have : y ^ q = t ^ q * (y / t) ^ q := by
    rw [← Real.mul_rpow ht.le (by positivity)]
    congr 1; field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem integrable_mu (g : ℝ → ℝ) :
    Integrable g (gaussianReal 0 1) ↔ Integrable (fun x => φ x * g x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
    (Filter.Eventually.of_forall fun x => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul]
  rfl

theorem integral_mu (g : ℝ → ℝ) :
    ∫ x, g x ∂(gaussianReal 0 1) = ∫ x, g x * φ x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]; rw [mul_comm]; rfl


theorem abs_rpow_eq (y σ : ℝ) : |y| ^ (2 / σ ^ 2) = (y ^ 2) ^ (1 / σ ^ 2) := by
  rw [← sq_abs y, ← Real.rpow_natCast |y| 2, ← Real.rpow_mul (abs_nonneg y)]
  congr 1
  push_cast; ring

theorem Lp_bound (σ : ℝ) (hσ : 1 < σ) (n : ℕ) :
    Integrable (fun x : ℝ => |aeval (σ * x) (hermite n)| ^ (2 / σ ^ 2)) (gaussianReal 0 1) ∧
    ∫ x, |aeval (σ * x) (hermite n)| ^ (2 / σ ^ 2) ∂(gaussianReal 0 1) ≤
      ((2 * σ) ^ (2 * n) * (n.factorial : ℝ)) ^ (1 / σ ^ 2) := by
  have hσ0 : 0 < σ := by linarith
  set q : ℝ := 1 / σ ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one (by positivity)]; nlinarith
  set t : ℝ := (2 * σ) ^ (2 * n) * (n.factorial : ℝ) with ht
  have ht0 : 0 < t := by positivity
  set h : ℝ → ℝ := fun x => aeval (σ * x) (hermite n) with hh
  have hQ : ∀ x, (Q σ n).eval x = h x := fun x => Q_eval σ n x
  have hcont : Continuous h := by
    have : h = fun x => (Q σ n).eval x := funext fun x => (hQ x).symm
    rw [this]; exact (Q σ n).continuous
  have hint2 : Integrable (fun x => h x ^ 2) (gaussianReal 0 1) := by
    rw [integrable_mu]
    refine (int_poly (Q σ n * Q σ n)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [eval_mul, hQ]; ring
  have hE : ∫ x, h x ^ 2 ∂(gaussianReal 0 1) = M σ n n := by
    rw [integral_mu]
    unfold M E
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [eval_mul, hQ]; ring
  have hMn : M σ n n ≤ t := by
    have := (M_bound σ hσ (n + n) n n rfl).2
    have e : f n * f n = (n.factorial : ℝ) := by rw [← sq, f_sq]
    rw [e] at this
    rw [ht, two_mul n]; exact this
  have hrw : (fun x : ℝ => |h x| ^ (2 / σ ^ 2)) = fun x => (h x ^ 2) ^ q := funext fun x => abs_rpow_eq _ _
  have hmeas : Continuous (fun x : ℝ => (h x ^ 2) ^ q) :=
    (hcont.pow 2).rpow_const (fun x => Or.inr hq0.le)
  have hbd : ∀ x, (h x ^ 2) ^ q ≤ t ^ q * (q * (h x ^ 2 / t) + (1 - q)) := fun x =>
    key_ineq _ _ _ (sq_nonneg _) ht0 hq0 hq1
  have hint_r : Integrable (fun x => t ^ q * (q * (h x ^ 2 / t) + (1 - q))) (gaussianReal 0 1) :=
    ((hint2.div_const t).const_mul q |>.add (integrable_const _)).const_mul _
  have hint : Integrable (fun x : ℝ => (h x ^ 2) ^ q) (gaussianReal 0 1) :=
    hint_r.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]; exact hbd x)
  rw [hrw]
  refine ⟨hint, ?_⟩
  calc ∫ x, (h x ^ 2) ^ q ∂(gaussianReal 0 1)
      ≤ ∫ x, t ^ q * (q * (h x ^ 2 / t) + (1 - q)) ∂(gaussianReal 0 1) :=
        integral_mono hint hint_r hbd
    _ = t ^ q * (q * ((M σ n n) / t) + (1 - q)) := by
        rw [integral_const_mul, integral_add ((hint2.div_const t).const_mul q) (integrable_const _),
          integral_const_mul, integral_div, hE]
        simp
    _ ≤ t ^ q * (q * 1 + (1 - q)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : M σ n n / t ≤ 1 := (div_le_one ht0).2 hMn
        nlinarith
    _ = t ^ q := by ring


theorem growth (σ : ℝ) (hσ : 1 < σ) :
    ∃ K : ℝ, ∀ n : ℕ, ((2 * σ) ^ (2 * n) * (n.factorial : ℝ)) ^ (1 / σ ^ 2) ≤ K * (n.factorial : ℝ) := by
  have hσ0 : 0 < σ := by linarith
  set q : ℝ := 1 / σ ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one (by positivity)]; nlinarith
  set r : ℝ := 1 - q with hr
  have hr0 : 0 < r := by linarith
  set c : ℝ := ((2 * σ) ^ 2) ^ q with hc
  have hc0 : 0 < c := by positivity
  set c' : ℝ := c ^ (1 / r) with hc'
  have hv := FloorSemiring.tendsto_pow_div_factorial_atTop c'
  have hu : Filter.Tendsto (fun n : ℕ => (c' ^ n / (n.factorial : ℝ)) ^ r) Filter.atTop (nhds 0) := by
    have := hv.rpow_const (p := r) (Or.inr hr0.le)
    rwa [Real.zero_rpow hr0.ne'] at this
  obtain ⟨K, hK⟩ := hu.bddAbove_range
  refine ⟨K, fun n => ?_⟩
  have hn0 : (0 : ℝ) < n.factorial := by positivity
  have hcn : (c' ^ n) ^ r = c ^ n := by
    rw [← Real.rpow_natCast c' n, ← Real.rpow_mul (by positivity), hc', ← Real.rpow_mul hc0.le,
      one_div, show r⁻¹ * (↑n * r) = (n : ℝ) by field_simp, Real.rpow_natCast]
  have hu_n : (c' ^ n / (n.factorial : ℝ)) ^ r ≤ K := hK ⟨n, rfl⟩
  rw [Real.div_rpow (by positivity) hn0.le, hcn] at hu_n
  have hnr : 0 < (n.factorial : ℝ) ^ r := by positivity
  have h1 : c ^ n ≤ K * (n.factorial : ℝ) ^ r := by
    rwa [div_le_iff₀ hnr] at hu_n
  have hsplit : (n.factorial : ℝ) = (n.factorial : ℝ) ^ q * (n.factorial : ℝ) ^ r := by
    rw [← Real.rpow_add hn0, hr]; simp
  have hlhs : ((2 * σ) ^ (2 * n) * (n.factorial : ℝ)) ^ q = c ^ n * (n.factorial : ℝ) ^ q := by
    have hb : (0 : ℝ) ≤ (2 * σ) ^ 2 := by positivity
    have e : (((2 * σ) ^ 2) ^ n) ^ q = (((2 * σ) ^ 2) ^ q) ^ n := by
      rw [← Real.rpow_natCast ((2 * σ) ^ 2) n, ← Real.rpow_mul hb, mul_comm (n : ℝ) q, Real.rpow_mul hb,
        Real.rpow_natCast]
    rw [Real.mul_rpow (by positivity) hn0.le, pow_mul, e]
  rw [hlhs]
  calc c ^ n * (n.factorial : ℝ) ^ q ≤ K * (n.factorial : ℝ) ^ r * (n.factorial : ℝ) ^ q :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = K * (n.factorial : ℝ) := by
        conv_rhs => rw [hsplit]
        ring


theorem main_aux : ∀ σ : ℝ, 1 < σ → ∃ K : ℝ, ∀ n : ℕ,
    MeasureTheory.Integrable (fun x : ℝ => |Polynomial.aeval (σ * x) (Polynomial.hermite n)| ^ (2 / σ ^ 2))
      (ProbabilityTheory.gaussianReal 0 1) ∧
    ∫ x, |Polynomial.aeval (σ * x) (Polynomial.hermite n)| ^ (2 / σ ^ 2)
      ∂(ProbabilityTheory.gaussianReal 0 1) ≤ K * (n.factorial : ℝ) := by
  intro σ hσ
  obtain ⟨K, hK⟩ := growth σ hσ
  exact ⟨K, fun n => ⟨(Lp_bound σ hσ n).1, (Lp_bound σ hσ n).2.trans (hK n)⟩⟩

end OMA.G495062

theorem OMA.solution : type_of% @OMA.S_mo_495062.main := OMA.G495062.main_aux
