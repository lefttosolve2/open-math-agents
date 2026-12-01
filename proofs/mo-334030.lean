import OMAStatements.S_mo_334030
import Mathlib

namespace OMA.MO334030

open MeasureTheory ProbabilityTheory Polynomial OMA.S_mo_334030

/-- The standard Gaussian. -/
noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1

lemma integrable_pow_gauss (k : ℕ) : Integrable (fun x : ℝ => x ^ k) γ := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (k : NNReal))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h2 := h.integrable_norm_rpow (by exact_mod_cast hk.ne') (by simp)
  refine Integrable.mono' h2 (by fun_prop) (ae_of_all _ fun x => ?_)
  simp

lemma integrable_poly (p : ℝ[X]) : Integrable (fun x : ℝ => p.eval x) γ := by
  have : (fun x : ℝ => p.eval x) = fun x => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i := by
    funext x
    rw [Polynomial.eval_eq_sum_range]
  rw [this]
  exact integrable_finsetSum _ fun i _ => (integrable_pow_gauss i).const_mul _

/-- Expectation of a polynomial under the standard Gaussian. -/
noncomputable def L (p : ℝ[X]) : ℝ := ∫ x, p.eval x ∂γ

lemma L_add (p q : ℝ[X]) : L (p + q) = L p + L q := by
  unfold L
  simp only [eval_add]
  exact integral_add (integrable_poly p) (integrable_poly q)

lemma L_smul (c : ℝ) (p : ℝ[X]) : L (C c * p) = c * L p := by
  unfold L
  simp only [eval_mul, eval_C]
  exact integral_const_mul _ _

lemma L_one : L 1 = 1 := by
  unfold L
  simp

/-- The standard Gaussian density. -/
noncomputable def φ (x : ℝ) : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)

lemma phi_eq : gaussianPDFReal 0 1 = φ := by
  funext x
  simp [gaussianPDFReal, φ]

lemma hasDerivAt_phi (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  have h0 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
    have h := (h0.neg).div_const 2
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2))
      ((√(2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * -x)) x := (h1.exp).const_mul _
  exact h2.congr_deriv (by unfold φ; ring)

lemma L_eq (p : ℝ[X]) : L p = ∫ x, φ x * p.eval x := by
  unfold L
  rw [integral_gaussianReal_eq_integral_smul (by norm_num), phi_eq]
  rfl

lemma int_leb (p : ℝ[X]) : Integrable (fun x : ℝ => φ x * p.eval x) := by
  have h := integrable_poly p
  unfold γ at h
  rw [gaussianReal_of_var_ne_zero _ (by norm_num),
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [gaussianPDF, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), phi_eq]

/-- Stein's lemma for polynomials. -/
lemma stein (p : ℝ[X]) : L (X * p) = L (derivative p) := by
  rw [L_eq, L_eq]
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => p.eval x) (u' := fun x : ℝ => (derivative p).eval x)
    (v := φ) (v' := fun x : ℝ => -x * φ x)
    (fun x _ => p.hasDerivAt x) (fun x _ => hasDerivAt_phi x)
    ((int_leb (X * p)).neg.congr (ae_of_all _ fun x => by simp; ring))
    ((int_leb (derivative p)).congr (ae_of_all _ fun x => by simp; ring))
    ((int_leb p).congr (ae_of_all _ fun x => by simp; ring))
  have e1 : (∫ x, φ x * (X * p).eval x) = -∫ x, p.eval x * (-x * φ x) := by
    rw [← integral_neg]
    congr 1
    funext x
    simp
    ring
  have e2 : (∫ x, φ x * (derivative p).eval x) = ∫ x, (derivative p).eval x * φ x := by
    congr 1
    funext x
    ring
  rw [e1, e2, key, neg_neg]

lemma L_sub (p q : ℝ[X]) : L (p - q) = L p - L q := by
  unfold L
  simp only [eval_sub]
  exact integral_sub (integrable_poly p) (integrable_poly q)

lemma L_zero : L 0 = 0 := by
  unfold L
  simp

/-- The probabilists' Hermite polynomials over `ℝ`. -/
noncomputable def He (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

lemma He_succ (n : ℕ) : He (n + 1) = X * He n - derivative (He n) := by
  unfold He
  rw [hermite_succ, Polynomial.map_sub, Polynomial.map_mul, map_X, derivative_map]

lemma He_zero : He 0 = 1 := by
  unfold He
  rw [hermite_zero]
  simp

/-- Gaussian integration against a Hermite polynomial is `n`-fold differentiation. -/
lemma herm (n : ℕ) : ∀ p : ℝ[X], L (He n * p) = L (derivative^[n] p) := by
  induction n with
  | zero => intro p; simp [He_zero]
  | succ n ih =>
    intro p
    have e : He (n + 1) * p = X * (He n * p) - derivative (He n) * p := by
      rw [He_succ]
      ring
    rw [e, L_sub, stein, derivative_mul, L_add, add_sub_cancel_left, ih,
      Function.iterate_succ_apply]

lemma He_monic (n : ℕ) : (He n).Monic := (hermite_monic n).map _

lemma He_natDegree (n : ℕ) : (He n).natDegree = n := by
  unfold He
  rw [(hermite_monic n).natDegree_map, natDegree_hermite]

/-- An even-degree Hermite polynomial is bounded below. -/
lemma He_bddBelow (n : ℕ) (hn : Even n) (hn0 : 0 < n) : ∃ B : ℝ, ∀ x : ℝ, -B ≤ (He n).eval x := by
  have hdeg : 0 < (He n).degree := by
    rw [← natDegree_pos_iff_degree_pos, He_natDegree]
    exact hn0
  have h1 : Filter.Tendsto (fun x => eval x (He n)) Filter.atTop Filter.atTop :=
    tendsto_atTop_of_leadingCoeff_nonneg _ hdeg (by rw [(He_monic n).leadingCoeff]; norm_num)
  have hq : ((He n).comp (-X)).natDegree = n := by
    rw [natDegree_comp, He_natDegree]
    simp
  have hlead : ((He n).comp (-X)).leadingCoeff = 1 := by
    rw [leadingCoeff_comp (by simp), (He_monic n).leadingCoeff, He_natDegree]
    simp [hn.neg_one_pow]
  have h2 : Filter.Tendsto (fun x => eval x ((He n).comp (-X))) Filter.atTop Filter.atTop :=
    tendsto_atTop_of_leadingCoeff_nonneg _
      (by rw [← natDegree_pos_iff_degree_pos, hq]; exact hn0) (by rw [hlead]; norm_num)
  have h3 : Filter.Tendsto (fun x => eval x (He n)) Filter.atBot Filter.atTop := by
    have := h2.comp Filter.tendsto_neg_atBot_atTop
    refine this.congr fun x => ?_
    simp
  have h4 : Filter.Tendsto (fun x => eval x (He n)) (Filter.cocompact ℝ) Filter.atTop := by
    rw [cocompact_eq_atBot_atTop]
    exact Filter.Tendsto.sup h3 h1
  obtain ⟨x0, hx0⟩ := (Polynomial.continuous (He n)).exists_forall_le h4
  exact ⟨-(He n).eval x0, fun x => by simpa using hx0 x⟩

/-- Gaussian moments. -/
noncomputable def g (k : ℕ) : ℝ := L (X ^ k)

lemma g_zero : g 0 = 1 := by simp [g, L_one]

lemma g_one : g 1 = 0 := by
  have := stein 1
  simp only [mul_one, derivative_one] at this
  rw [g, pow_one, this, L_zero]

lemma g_succ_succ (k : ℕ) : g (k + 2) = (k + 1) * g k := by
  have := stein (X ^ (k + 1))
  rw [← pow_succ', derivative_X_pow] at this
  rw [g, this, g]
  have e : (C ((k + 1 : ℕ) : ℝ) * X ^ (k + 1 - 1) : ℝ[X]) = C ((k : ℝ) + 1) * X ^ k := by
    simp
  rw [e, L_smul]

/-- The polynomial density `1 + c He_n` with respect to the standard Gaussian. -/
noncomputable def q (c : ℝ) (n : ℕ) : ℝ[X] := 1 + C c * He n

/-- The measure with density `1 + c He_n` with respect to the standard Gaussian. -/
noncomputable def ν (c : ℝ) (n : ℕ) : Measure ℝ :=
  γ.withDensity (fun x => ENNReal.ofReal ((q c n).eval x))

lemma meas_q (c : ℝ) (n : ℕ) : Measurable (fun x : ℝ => ENNReal.ofReal ((q c n).eval x)) :=
  ENNReal.measurable_ofReal.comp (Polynomial.continuous _).measurable

lemma int_nu (c : ℝ) (n : ℕ) (hq : ∀ x, 0 ≤ (q c n).eval x) (p : ℝ[X]) :
    Integrable (fun x => p.eval x) (ν c n) ∧ ∫ x, p.eval x ∂(ν c n) = L (q c n * p) := by
  unfold ν
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' (meas_q c n)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (integrable_poly (q c n * p)).congr (ae_of_all _ fun x => ?_)
    simp [ENNReal.toReal_ofReal (hq x)]
  · rw [integral_withDensity_eq_integral_toReal_smul (meas_q c n)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    unfold L
    congr 1
    funext x
    simp [ENNReal.toReal_ofReal (hq x)]

lemma L_q_pow (c : ℝ) (n k : ℕ) :
    L (q c n * X ^ k) = g k + c * (k.descFactorial n : ℝ) * g (k - n) := by
  have e : q c n * X ^ k = X ^ k + C c * (He n * X ^ k) := by
    unfold q
    ring
  rw [e, L_add, L_smul, herm, iterate_derivative_X_pow_eq_C_mul, L_smul]
  unfold g
  ring

lemma mom_nu (c : ℝ) (n : ℕ) (hq : ∀ x, 0 ≤ (q c n).eval x) (k : ℕ) :
    mom (ν c n) k = g k + c * (k.descFactorial n : ℝ) * g (k - n) := by
  have h := (int_nu c n hq (X ^ k)).2
  simp only [eval_pow, eval_X] at h
  rw [mom, h, L_q_pow]

lemma integrable_nu (c : ℝ) (n : ℕ) (hq : ∀ x, 0 ≤ (q c n).eval x) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (ν c n) := by
  have h := (int_nu c n hq (X ^ k)).1
  simpa only [eval_pow, eval_X] using h

lemma prob_nu (c : ℝ) (n : ℕ) (hn : 0 < n) (hq : ∀ x, 0 ≤ (q c n).eval x) :
    IsProbabilityMeasure (ν c n) := by
  constructor
  have h1 : L (q c n) = 1 := by
    have := L_q_pow c n 0
    rw [pow_zero, mul_one, Nat.descFactorial_of_lt hn, g_zero] at this
    simpa using this
  unfold ν
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_poly _) (ae_of_all _ hq)]
  have : (∫ x, (q c n).eval x ∂γ) = 1 := h1
  rw [this, ENNReal.ofReal_one]

/-! ### Exponential generating functions -/

/-- EGF of the Gaussian moments. -/
noncomputable def Gser : PowerSeries ℝ := PowerSeries.mk (fun k => g k / (k.factorial : ℝ))

/-- EGF of the moments of `μ`. -/
noncomputable def Mser (μ : Measure ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun k => mom μ k / (k.factorial : ℝ))

/-- EGF of the shifted cumulants of `μ` (the derivative of the cumulant EGF). -/
noncomputable def Kser (μ : Measure ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun k => cum μ (k + 1) / (k.factorial : ℝ))

lemma dGser : PowerSeries.derivative ℝ Gser = PowerSeries.X * Gser := by
  ext N
  rw [PowerSeries.coeff_derivative]
  cases N with
  | zero => simp [Gser, g_one]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [Gser, PowerSeries.coeff_mk]
    rw [g_succ_succ]
    have hf : ((k + 1 + 1).factorial : ℝ) = (k + 2) * (k + 1) * k.factorial := by
      push_cast [Nat.factorial_succ]
      ring
    rw [hf]
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h3 : ((k : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma Mser_nu (c : ℝ) (n : ℕ) (hq : ∀ x, 0 ≤ (q c n).eval x) :
    Mser (ν c n) = Gser * (1 + PowerSeries.C c * PowerSeries.X ^ n) := by
  ext k
  have e : Gser * (1 + PowerSeries.C c * PowerSeries.X ^ n) =
      Gser + PowerSeries.C c * (Gser * PowerSeries.X ^ n) := by ring
  rw [e, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  simp only [Mser, Gser, PowerSeries.coeff_mk]
  rw [mom_nu c n hq]
  by_cases hk : n ≤ k
  · rw [if_pos hk]
    have hfac : (((k - n).factorial : ℕ) : ℝ) * (k.descFactorial n : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial hk
    have h1 : ((k - n).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [← hfac]
    rw [← hfac] at h2
    have h3 : (k.descFactorial n : ℝ) ≠ 0 := right_ne_zero_of_mul h2
    field_simp
  · rw [if_neg hk, Nat.descFactorial_of_lt (not_le.mp hk)]
    simp

lemma cum_succ (μ : Measure ℝ) (N : ℕ) : cum μ (N + 1) = mom μ (N + 1) -
    ∑ k : Fin N, (N.choose k : ℝ) * cum μ (k + 1) * mom μ (N - k) := by
  rw [cum]

lemma mom_rec (μ : Measure ℝ) (h0 : mom μ 0 = 1) (N : ℕ) :
    mom μ (N + 1) = ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * cum μ (k + 1) * mom μ (N - k) := by
  rw [Finset.sum_range_succ, cum_succ μ N,
    Fin.sum_univ_eq_sum_range (fun k => (N.choose k : ℝ) * cum μ (k + 1) * mom μ (N - k)) N]
  simp [h0]

lemma dMser (μ : Measure ℝ) (h0 : mom μ 0 = 1) :
    PowerSeries.derivative ℝ (Mser μ) = Kser μ * Mser μ := by
  ext N
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Mser, Kser, PowerSeries.coeff_mk]
  rw [mom_rec μ h0 N, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc : ((N.choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((N - k).factorial : ℝ) =
      (N.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have hf : ((N + 1).factorial : ℝ) = (N + 1) * N.factorial := by
    push_cast [Nat.factorial_succ]
    ring
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((N - k).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (N.factorial : ℝ) ≠ 0 := by positivity
  have h4 : ((N : ℝ) + 1) ≠ 0 := by positivity
  have h5 : ((N.choose k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk').ne'
  rw [hf, ← hc]
  field_simp

/-- The key identity for the cumulant series of the tilted Gaussian. -/
lemma Kser_nu (c : ℝ) (n : ℕ) (hn : 0 < n) (hq : ∀ x, 0 ≤ (q c n).eval x) :
    Kser (ν c n) * (1 + PowerSeries.C c * PowerSeries.X ^ n) =
      PowerSeries.X * (1 + PowerSeries.C c * PowerSeries.X ^ n) +
        PowerSeries.C (c * n) * PowerSeries.X ^ (n - 1) := by
  have h0 : mom (ν c n) 0 = 1 := by
    rw [mom_nu c n hq, Nat.descFactorial_of_lt hn, g_zero]
    simp
  have hM := Mser_nu c n hq
  have h1 := dMser (ν c n) h0
  have h2 : PowerSeries.derivative ℝ (Mser (ν c n)) =
      PowerSeries.X * Mser (ν c n) +
        Gser * (PowerSeries.C (c * n) * PowerSeries.X ^ (n - 1)) := by
    rw [hM, Derivation.leibniz, dGser]
    simp only [map_add, Derivation.leibniz, PowerSeries.derivative_pow, PowerSeries.derivative_C,
      PowerSeries.derivative_X, PowerSeries.derivative_one, smul_eq_mul, map_mul, map_natCast]
    ring
  have hne : Mser (ν c n) ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.coeff 0) h
    simp [Mser, h0] at this
  apply mul_left_cancel₀ hne
  calc Mser (ν c n) * (Kser (ν c n) * (1 + PowerSeries.C c * PowerSeries.X ^ n))
      = PowerSeries.derivative ℝ (Mser (ν c n)) * (1 + PowerSeries.C c * PowerSeries.X ^ n) := by
        rw [h1]; ring
    _ = (PowerSeries.X * Mser (ν c n) + Gser * (PowerSeries.C (c * n) * PowerSeries.X ^ (n - 1)))
          * (1 + PowerSeries.C c * PowerSeries.X ^ n) := by rw [h2]
    _ = PowerSeries.X * Mser (ν c n) * (1 + PowerSeries.C c * PowerSeries.X ^ n) +
          (Gser * (1 + PowerSeries.C c * PowerSeries.X ^ n)) *
            (PowerSeries.C (c * n) * PowerSeries.X ^ (n - 1)) := by ring
    _ = _ := by rw [← hM]; ring

/-- Support of a power series satisfying the key identity. -/
lemma support_of_identity (K : PowerSeries ℝ) (c : ℝ) (n : ℕ) (hn : 3 ≤ n)
    (hK : K * (1 + PowerSeries.C c * PowerSeries.X ^ n) =
      PowerSeries.X * (1 + PowerSeries.C c * PowerSeries.X ^ n) +
        PowerSeries.C (c * n) * PowerSeries.X ^ (n - 1)) :
    ∀ N : ℕ, N ≠ 1 → ¬ n ∣ N + 1 → PowerSeries.coeff N K = 0 := by
  have key : ∀ N : ℕ, PowerSeries.coeff N K +
      c * (if n ≤ N then PowerSeries.coeff (N - n) K else 0) =
      (if N = 1 then 1 else 0) + c * (if N = n + 1 then 1 else 0) +
        c * n * (if N = n - 1 then 1 else 0) := by
    intro N
    have e1 : K * (1 + PowerSeries.C c * PowerSeries.X ^ n) =
        K + PowerSeries.C c * (K * PowerSeries.X ^ n) := by ring
    have e2 : PowerSeries.X * (1 + PowerSeries.C c * PowerSeries.X ^ n) +
        PowerSeries.C (c * n) * PowerSeries.X ^ (n - 1) =
        PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ (n + 1) +
          PowerSeries.C (c * n) * PowerSeries.X ^ (n - 1) := by ring
    have := congrArg (PowerSeries.coeff N) hK
    rw [e1, e2] at this
    rw [map_add, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow] at this
    exact this
  have h1 : PowerSeries.coeff 1 K = 1 := by
    have := key 1
    rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)] at this
    simpa using this
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN1 hdiv
    have hk := key N
    rw [if_neg hN1, if_neg (fun h : N = n - 1 => hdiv ⟨1, by omega⟩)] at hk
    by_cases hle : n ≤ N
    · rw [if_pos hle] at hk
      by_cases hN : N = n + 1
      · rw [if_pos hN] at hk
        have : N - n = 1 := by omega
        rw [this, h1] at hk
        linarith
      · rw [if_neg hN] at hk
        have hz : PowerSeries.coeff (N - n) K = 0 := by
          apply ih (N - n) (by omega) (by omega)
          intro hd
          apply hdiv
          have : N + 1 = (N - n + 1) + n := by omega
          rw [this]
          exact Dvd.dvd.add hd (dvd_refl n)
        rw [hz] at hk
        simpa using hk
    · rw [if_neg hle, if_neg (by omega)] at hk
      simpa using hk

lemma cum_nu_zero (c : ℝ) (n : ℕ) (hn : 3 ≤ n) (hq : ∀ x, 0 ≤ (q c n).eval x) (i : ℕ)
    (hi2 : i ≠ 2) (hdiv : ¬ n ∣ i) : cum (ν c n) i = 0 := by
  cases i with
  | zero => rw [cum]
  | succ N =>
    have h := support_of_identity (Kser (ν c n)) c n hn (Kser_nu c n (by omega) hq) N
      (by omega) hdiv
    simp only [Kser, PowerSeries.coeff_mk] at h
    have hf : (N.factorial : ℝ) ≠ 0 := by positivity
    exact (div_eq_zero_iff.mp h).resolve_right hf

lemma nu_ne_gauss (c : ℝ) (n : ℕ) (hn : 3 ≤ n) (hc : c ≠ 0) (hq : ∀ x, 0 ≤ (q c n).eval x)
    (m : ℝ) (v : NNReal) : ν c n ≠ gaussianReal m v := by
  intro h
  have hp := prob_nu c n (by omega) hq
  have m1 : mom (ν c n) 1 = 0 := by
    rw [mom_nu c n hq, Nat.descFactorial_of_lt (by omega), g_one]
    simp
  have m2 : mom (ν c n) 2 = 1 := by
    rw [mom_nu c n hq, Nat.descFactorial_of_lt (by omega), g_succ_succ 0, g_zero]
    simp
  have e1 : (∫ x, id x ∂(ν c n)) = mom (ν c n) 1 := by simp [mom]
  have e2 : (∫ x, (id ^ 2) x ∂(ν c n)) = mom (ν c n) 2 := by simp [mom]
  have hm : m = 0 := by
    have := integral_id_gaussianReal (μ := m) (v := v)
    rw [← h] at this
    have e : (∫ x, x ∂(ν c n)) = mom (ν c n) 1 := by simp [mom]
    rw [e, m1] at this
    exact this.symm
  have hv : v = 1 := by
    have hvar := variance_id_gaussianReal (μ := m) (v := v)
    rw [← h] at hvar
    have hL2 : MemLp id 2 (ν c n) := by
      rw [h]
      exact memLp_id_gaussianReal 2
    rw [variance_eq_sub hL2, e2, e1, m1, m2] at hvar
    have : (v : ℝ) = 1 := by linarith
    exact_mod_cast this
  rw [hm, hv] at h
  have mn : mom (ν c n) n = g n + c * n.factorial := by
    rw [mom_nu c n hq, Nat.descFactorial_self, Nat.sub_self, g_zero]
    ring
  have mn' : mom (ν c n) n = g n := by
    rw [h]
    simp [mom, g, L]
  have hz : c * (n.factorial : ℝ) = 0 := by linarith
  rcases mul_eq_zero.mp hz with h0 | h0
  · exact hc h0
  · exact (by positivity : (n.factorial : ℝ) ≠ 0) h0

lemma count_bound (c : ℝ) (n : ℕ) (hn : 3 ≤ n) (hq : ∀ x, 0 ≤ (q c n).eval x) (N : ℕ) :
    (({i : ℕ | i ∈ Finset.Icc 1 N ∧ cum (ν c n) i ≠ 0}).ncard : ℝ) ≤ 1 + (N : ℝ) / n := by
  have hsub : {i : ℕ | i ∈ Finset.Icc 1 N ∧ cum (ν c n) i ≠ 0} ⊆
      ↑(insert 2 ((Finset.Icc 1 (N / n)).image (fun j => n * j))) := by
    rintro i ⟨hi, hne⟩
    rw [Finset.mem_Icc] at hi
    by_cases h2 : i = 2
    · simp [h2]
    · have hdvd : n ∣ i := by
        by_contra hd
        exact hne (cum_nu_zero c n hn hq i h2 hd)
      obtain ⟨j, rfl⟩ := hdvd
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe, Finset.mem_Icc]
      right
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp at hi
        · exact hj
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hi.2)
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 : (insert 2 ((Finset.Icc 1 (N / n)).image (fun j => n * j))).card ≤ 1 + N / n := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_image_le (s := Finset.Icc 1 (N / n)) (f := fun j => n * j)
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
    omega
  have h3 : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := Nat.cast_div_le
  have h4 : (({i : ℕ | i ∈ Finset.Icc 1 N ∧ cum (ν c n) i ≠ 0}).ncard : ℝ) ≤
      ((1 + N / n : ℕ) : ℝ) := by
    exact_mod_cast h1.trans h2
  push_cast at h4
  linarith

end OMA.MO334030

open MeasureTheory ProbabilityTheory Polynomial OMA.S_mo_334030 OMA.MO334030 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334030.main) := by
  rintro ⟨c₀, hc₀, H⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / c₀)
  have hk4 : 4 < (k : ℝ) * c₀ := (div_lt_iff₀ hc₀).mp hk
  obtain ⟨B, hB⟩ := He_bddBelow (2 * (k + 2)) ⟨k + 2, by omega⟩ (by omega)
  have hcpos : 0 < 1 / (|B| + 1) := by positivity
  have hq : ∀ x, 0 ≤ (q (1 / (|B| + 1)) (2 * (k + 2))).eval x := by
    intro x
    simp only [q, eval_add, eval_one, eval_mul, eval_C]
    have h2 : -|B| ≤ (He (2 * (k + 2))).eval x := (neg_le_neg (le_abs_self B)).trans (hB x)
    have h3 : 1 / (|B| + 1) * (-|B|) ≤ 1 / (|B| + 1) * (He (2 * (k + 2))).eval x :=
      mul_le_mul_of_nonneg_left h2 hcpos.le
    have h4 : 1 / (|B| + 1) * |B| ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith
    linarith
  have hP := prob_nu (1 / (|B| + 1)) (2 * (k + 2)) (by omega) hq
  obtain ⟨N, hN, hle⟩ := H (ν (1 / (|B| + 1)) (2 * (k + 2))) hP
    (integrable_nu _ _ hq) (nu_ne_gauss _ _ (by omega) hcpos.ne' hq) (k + 1)
  have hb := count_bound (1 / (|B| + 1)) (2 * (k + 2)) (by omega) hq N
  have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hn : ((2 * (k + 2) : ℕ) : ℝ) = 2 * ((k : ℝ) + 2) := by push_cast; ring
  rw [hn] at hb
  have hdiv : (N : ℝ) / (2 * ((k : ℝ) + 2)) ≤ c₀ * N / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have h8 : 8 ≤ c₀ * (2 * ((k : ℝ) + 2)) := by nlinarith
    nlinarith
  have hbig : 4 < c₀ * N := by nlinarith
  linarith
