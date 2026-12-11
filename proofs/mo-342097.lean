import OMAStatements.S_mo_342097

open OMA.S_mo_342097

namespace OMA.P_mo_342097

open MeasureTheory Real Set Filter Complex

/-! ### Section 1: Elementary helpers -/

lemma tanh_neg (x : ℝ) : Real.tanh (-x) = -Real.tanh x := by
  simp [Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg, neg_div]

lemma hermite_aeval_neg (n : ℕ) (x : ℝ) :
    Polynomial.aeval (-x) (Polynomial.hermite n) =
      (-1 : ℝ) ^ n * Polynomial.aeval x (Polynomial.hermite n) := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hmem : (Polynomial.hermite n).coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
  have heven : Even (n + k) := by
    by_contra hodd
    exact hmem (Polynomial.coeff_hermite_of_odd_add (Nat.not_even_iff_odd.mp hodd))
  have hpow : (-1 : ℝ) ^ k = (-1 : ℝ) ^ n := by
    obtain ⟨r, hr⟩ := heven
    have h1 : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ k) = 1 := by
      rw [← pow_add, hr, ← two_mul, pow_mul]
      norm_num
    have h2 : (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1 := neg_one_pow_eq_or ℝ n
    rcases h2 with h | h <;> simp [h] at h1 ⊢ <;> linarith
  rw [neg_eq_neg_one_mul x, mul_pow, hpow]
  ring

lemma hermite_derivative_eq (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      Polynomial.C (n + 1 : ℤ) * Polynomial.hermite n := by
  induction n with
  | zero =>
    rw [Polynomial.hermite_one, Polynomial.hermite_zero]
    simp
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), Polynomial.derivative_sub,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, ih,
      Polynomial.derivative_C_mul, Polynomial.hermite_succ n]
    have hc : Polynomial.C ((n + 1 : ℕ) + 1 : ℤ) = 1 + Polynomial.C (n + 1 : ℤ) := by
      rw [show ((n + 1 : ℕ) + 1 : ℤ) = 1 + (n + 1 : ℤ) by push_cast; ring, map_add, map_one]
    rw [hc]
    ring

lemma hermite_succ_aeval_mul_gaussian (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite (n + 1)) * Real.exp (-(x ^ 2 / 2)) =
      -deriv (fun y : ℝ => Polynomial.aeval y (Polynomial.hermite n) * Real.exp (-(y ^ 2 / 2))) x := by
  have hd1 : HasDerivAt (fun y : ℝ => Polynomial.aeval y (Polynomial.hermite n))
      (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n))) x := by
    have := (Polynomial.differentiable_aeval (Polynomial.hermite n) x).hasDerivAt
    rwa [Polynomial.deriv_aeval] at this
  have hd2 : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
      (-x * Real.exp (-(x ^ 2 / 2))) x := by
    have h0 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have hneg : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
      have h2 : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2))
          (-(((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 / 2)) x :=
        ((h0.pow 2).div_const 2).neg
      have h2' : -(((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 / 2) = -x := by norm_num
      rwa [h2'] at h2
    have hex := hneg.exp
    rwa [mul_comm] at hex
  have hm : HasDerivAt (fun y : ℝ => Polynomial.aeval y (Polynomial.hermite n) * Real.exp (-(y ^ 2 / 2)))
      (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n)) * Real.exp (-(x ^ 2 / 2)) +
        Polynomial.aeval x (Polynomial.hermite n) * (-x * Real.exp (-(x ^ 2 / 2)))) x :=
    hd1.mul hd2
  rw [hm.deriv, Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X]
  ring

lemma abs_sin_le_abs' (t : ℝ) : |Real.sin t| ≤ |t| :=
  Real.abs_sin_le_abs

lemma self_le_sinh {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hmono : MonotoneOn (fun t : ℝ => Real.sinh t - t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x _ => ?_
    have hd : HasDerivAt (fun t : ℝ => Real.sinh t - t) (Real.cosh x - 1) x :=
      (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    rw [hd.deriv]
    linarith [Real.one_le_cosh x]
  have h0 := hmono (mem_Ici.mpr le_rfl) hu hu
  simp only [Real.sinh_zero, sub_zero] at h0
  linarith

lemma sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u :=
  lt_of_lt_of_le hu (self_le_sinh hu.le)

lemma sinh_le_half_exp {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ Real.exp u / 2 := by
  rw [Real.sinh_eq]
  linarith [Real.exp_pos (-u)]

lemma integrable_abs_pow_mul_exp_neg_mul_sq (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-b * x ^ 2)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  have hpos : IntegrableOn (fun x : ℝ => |x| ^ n * Real.exp (-b * x ^ 2)) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq hb (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1 : ℝ) < (n : ℝ))).congr_fun
      (fun x hx => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast, abs_of_pos hx]
  refine ⟨?_, hpos⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, abs_neg, neg_sq, neg_preimage, neg_Iic, neg_zero]
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hpos

lemma factorial_upper_bound : ∀ n : ℕ, 1 ≤ n →
    (n.factorial : ℝ) ≤ Real.exp 1 * n * ((n : ℝ) / Real.exp 1) ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [mul_inv_cancel₀ (Real.exp_pos 1).ne']
  | succ n hn ih =>
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hexp : Real.exp 1 < (((n : ℝ) + 1) / n) ^ (n + 1) := by
      have h1 : (n : ℝ) / ((n : ℝ) + 1) < Real.exp (-(1 / ((n : ℝ) + 1))) := by
        have hlt := Real.add_one_lt_exp (neg_ne_zero.mpr (by positivity) : -(1 / ((n : ℝ) + 1)) ≠ 0)
        linarith [show 1 - 1 / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) by field_simp; ring]
      have hpow : ((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1) < (Real.exp (-(1 / ((n : ℝ) + 1)))) ^ (n + 1) :=
        pow_lt_pow_left₀ h1 (by positivity) (Nat.succ_ne_zero n)
      have he : (Real.exp (-(1 / ((n : ℝ) + 1)))) ^ (n + 1) = (Real.exp 1)⁻¹ := by
        rw [← Real.exp_nat_mul]
        have : ((n + 1 : ℕ) : ℝ) * (-(1 / ((n : ℝ) + 1))) = -1 := by
          push_cast; field_simp
        rw [this, Real.exp_neg]
      rw [he] at hpow
      have hinv2 : (((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1))⁻¹ = (((n : ℝ) + 1) / n) ^ (n + 1) := by
        rw [← inv_pow, inv_div]
      rw [← hinv2]
      exact lt_inv_of_lt_inv₀ (by positivity) hpow
    rw [Nat.factorial_succ]
    push_cast
    calc ((n : ℝ) + 1) * (n.factorial : ℝ)
        ≤ ((n : ℝ) + 1) * (Real.exp 1 * n * ((n : ℝ) / Real.exp 1) ^ n) := by gcongr
      _ = Real.exp 1 * ((n : ℝ) + 1) * (Real.exp 1 * ((n : ℝ) ^ (n + 1) / (Real.exp 1) ^ (n + 1))) := by
          rw [div_pow, pow_succ (Real.exp 1) n, pow_succ (n : ℝ) n]
          field_simp
      _ ≤ Real.exp 1 * ((n : ℝ) + 1) * ((((n : ℝ) + 1) / n) ^ (n + 1) * ((n : ℝ) ^ (n + 1) / (Real.exp 1) ^ (n + 1))) := by
          gcongr
      _ = Real.exp 1 * ((n : ℝ) + 1) * (((n : ℝ) + 1) / Real.exp 1) ^ (n + 1) := by
          rw [div_pow, div_pow]
          field_simp

/-! ### Section 2: Fourier identities for Hermite polynomials -/

noncomputable def fourierHermite (n : ℕ) (x : ℝ) : ℂ :=
  ∫ ξ : ℝ, (Complex.I * ξ) ^ n * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x)

lemma integrable_fourierHermite_integrand (n : ℕ) (x : ℝ) :
    Integrable (fun ξ : ℝ => (Complex.I * ξ) ^ n * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x)) := by
  refine (integrable_abs_pow_mul_exp_neg_mul_sq n (by norm_num : (0 : ℝ) < 1 / 2)).mono'
    (by fun_prop) (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp]
  have hre : (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x).re = -(1 / 2 : ℝ) * ξ ^ 2 := by
    rw [show -(ξ : ℂ) ^ 2 / 2 - Complex.I * (ξ : ℂ) * (x : ℂ) =
        ((-(1 / 2 : ℝ) * ξ ^ 2 : ℝ) : ℂ) + ((-(ξ * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hre]

lemma fourierHermite_zero (x : ℝ) :
    fourierHermite 0 x = (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2) := by
  unfold fourierHermite
  simp only [pow_zero, one_mul]
  have heq : (fun ξ : ℝ => Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x)) =
      (fun ξ : ℝ => Complex.exp (-(1 / 2 : ℂ) * (ξ : ℂ) ^ 2 + (-Complex.I * x) * ξ + 0)) := by
    ext ξ; congr 1; ring
  rw [heq, integral_cexp_quadratic (by norm_num : (-(1 / 2 : ℂ)).re < 0)]
  have h1 : (Real.pi : ℂ) / -(-(1 / 2 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : ((2 * Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  have h3 : (0 : ℂ) - (-Complex.I * x) ^ 2 / (4 * -(1 / 2 : ℂ)) = -(x : ℂ) ^ 2 / 2 := by
    rw [mul_pow, neg_sq, Complex.I_sq]
    ring
  rw [h1, h2, h3]

lemma fourierHermite_one (x : ℝ) :
    fourierHermite 1 x = (x : ℂ) * fourierHermite 0 x := by
  unfold fourierHermite
  simp only [pow_one, pow_zero, one_mul]
  let u : ℝ → ℂ := fun ξ => Complex.exp (-Complex.I * ξ * x)
  let u' : ℝ → ℂ := fun ξ => -Complex.I * x * Complex.exp (-Complex.I * ξ * x)
  let v : ℝ → ℂ := fun ξ => Complex.exp (-(ξ : ℂ) ^ 2 / 2)
  let v' : ℝ → ℂ := fun ξ => -(ξ : ℂ) * Complex.exp (-(ξ : ℂ) ^ 2 / 2)
  have hu : ∀ ξ ∈ tsupport v, HasDerivAt u (u' ξ) ξ := by
    intro ξ _
    have hd : HasDerivAt (fun t : ℝ => -Complex.I * (t : ℂ) * x) (-Complex.I * x) ξ := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul (-Complex.I)).mul_const (x : ℂ)
      simpa using this
    simpa [u, u', mul_comm] using hd.cexp
  have hv : ∀ ξ ∈ tsupport u, HasDerivAt v (v' ξ) ξ := by
    intro ξ _
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 ξ := Complex.ofRealCLM.hasDerivAt
    have hd : HasDerivAt (fun t : ℝ => -(t : ℂ) ^ 2 / 2) (-(ξ : ℂ)) ξ := by
      have h2 : HasDerivAt (fun t : ℝ => -(t : ℂ) ^ 2 / 2) (-(2 * (ξ : ℂ) ^ 1 * 1) / 2) ξ :=
        ((h0.pow 2).neg).div_const 2
      have h2' : -(2 * (ξ : ℂ) ^ 1 * 1) / 2 = -(ξ : ℂ) := by ring
      rwa [h2'] at h2
    have hce := hd.cexp
    rw [mul_comm] at hce
    exact hce
  have huv' : Integrable (u * v') := by
    have heq : u * v' = fun ξ : ℝ => Complex.I * ((Complex.I * ξ) * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x)) := by
      ext ξ
      simp only [Pi.mul_apply, u, v']
      have hexp_mul : Complex.exp (-Complex.I * ξ * x) * Complex.exp (-(ξ : ℂ) ^ 2 / 2) =
          Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x) := by
        rw [← Complex.exp_add]; ring_nf
      calc Complex.exp (-Complex.I * ξ * x) * (-ξ * Complex.exp (-(ξ : ℂ) ^ 2 / 2))
          = -(ξ * (Complex.exp (-Complex.I * ξ * x) * Complex.exp (-(ξ : ℂ) ^ 2 / 2))) := by ring
        _ = (Complex.I * Complex.I) * (ξ * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x)) := by
            rw [hexp_mul, Complex.I_mul_I, neg_one_mul]
        _ = Complex.I * (Complex.I * ξ * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x)) := by ring
    rw [heq]
    simpa using (integrable_fourierHermite_integrand 1 x).const_mul Complex.I
  have hu'v : Integrable (u' * v) := by
    have heq : u' * v = fun ξ : ℝ => (-Complex.I * x) * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x) := by
      ext ξ
      simp only [Pi.mul_apply, u', v, mul_assoc, ← Complex.exp_add]
      ring_nf
    rw [heq]
    simpa using (integrable_fourierHermite_integrand 0 x).const_mul (-Complex.I * x)
  have huv : Integrable (u * v) := by
    have heq : u * v = fun ξ : ℝ => Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x) := by
      ext ξ; simp only [Pi.mul_apply, u, v, ← Complex.exp_add]; ring_nf
    rw [heq]
    simpa using integrable_fourierHermite_integrand 0 x
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  have hlhs : ∫ ξ : ℝ, (Complex.I * ξ) * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x) =
      -Complex.I * ∫ ξ : ℝ, (u * v') ξ := by
    rw [← integral_const_mul]
    congr 1; ext ξ
    simp only [Pi.mul_apply, u, v']
    have hexp_mul : Complex.exp (-Complex.I * ξ * x) * Complex.exp (-(ξ : ℂ) ^ 2 / 2) =
        Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x) := by
      rw [← Complex.exp_add]; ring_nf
    rw [← hexp_mul]
    ring
  simp only [Pi.mul_apply] at hlhs
  rw [hlhs, hibp]
  have hrhs : -Complex.I * -∫ ξ : ℝ, u' ξ * v ξ =
      ∫ ξ : ℝ, Complex.I * ((u' * v) ξ) := by
    rw [neg_mul_neg, ← integral_const_mul]
    rfl
  rw [hrhs, ← integral_const_mul]
  congr 1; ext ξ
  simp only [Pi.mul_apply, u', v]
  have hexp_mul : Complex.exp (-Complex.I * ξ * x) * Complex.exp (-(ξ : ℂ) ^ 2 / 2) =
      Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x) := by
    rw [← Complex.exp_add]; ring_nf
  calc Complex.I * (-Complex.I * x * Complex.exp (-Complex.I * ξ * x) * Complex.exp (-(ξ : ℂ) ^ 2 / 2))
      = -(Complex.I * Complex.I) * (x * (Complex.exp (-Complex.I * ξ * x) * Complex.exp (-(ξ : ℂ) ^ 2 / 2))) := by ring
    _ = x * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x) := by
        rw [Complex.I_mul_I, neg_neg, one_mul, hexp_mul]

lemma fourierHermite_succ_succ (n : ℕ) (x : ℝ) :
    fourierHermite (n + 2) x = (x : ℂ) * fourierHermite (n + 1) x - (n + 1 : ℂ) * fourierHermite n x := by
  unfold fourierHermite
  let u : ℝ → ℂ := fun ξ => (Complex.I * ξ) ^ (n + 1) * Complex.exp (-Complex.I * ξ * x)
  let u' : ℝ → ℂ := fun ξ =>
    ((n + 1 : ℂ) * Complex.I * (Complex.I * ξ) ^ n + (Complex.I * ξ) ^ (n + 1) * (-Complex.I * x)) *
      Complex.exp (-Complex.I * ξ * x)
  let v : ℝ → ℂ := fun ξ => Complex.exp (-(ξ : ℂ) ^ 2 / 2)
  let v' : ℝ → ℂ := fun ξ => -(ξ : ℂ) * Complex.exp (-(ξ : ℂ) ^ 2 / 2)
  have hu : ∀ ξ ∈ tsupport v, HasDerivAt u (u' ξ) ξ := by
    intro ξ _
    have hd1 : HasDerivAt (fun t : ℝ => (Complex.I * (t : ℂ)) ^ (n + 1))
        ((n + 1 : ℂ) * (Complex.I * ξ) ^ n * Complex.I) ξ := by
      have hlin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I ξ := by
        have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 ξ := Complex.ofRealCLM.hasDerivAt
        have h1 := h0.const_mul Complex.I
        rwa [mul_one] at h1
      have hp : HasDerivAt (fun t : ℝ => (Complex.I * (t : ℂ)) ^ (n + 1))
          (((n + 1 : ℕ) : ℂ) * (Complex.I * ξ) ^ n * Complex.I) ξ := hlin.pow (n + 1)
      push_cast at hp
      exact hp
    have hd2 : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (t : ℂ) * x))
        (Complex.exp (-Complex.I * ξ * x) * (-Complex.I * x)) ξ := by
      have hlin : HasDerivAt (fun t : ℝ => -Complex.I * (t : ℂ) * x) (-Complex.I * x) ξ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul (-Complex.I)).mul_const (x : ℂ)
      exact hlin.cexp
    have hm := hd1.mul hd2
    have hm_eq : ((n + 1 : ℂ) * (Complex.I * ξ) ^ n * Complex.I) * Complex.exp (-Complex.I * ξ * x) +
        (Complex.I * ξ) ^ (n + 1) * (Complex.exp (-Complex.I * ξ * x) * (-Complex.I * x)) = u' ξ := by
      dsimp only [u']; ring
    rw [hm_eq] at hm
    exact hm
  have hv : ∀ ξ ∈ tsupport u, HasDerivAt v (v' ξ) ξ := by
    intro ξ _
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 ξ := Complex.ofRealCLM.hasDerivAt
    have hd : HasDerivAt (fun t : ℝ => -(t : ℂ) ^ 2 / 2) (-(ξ : ℂ)) ξ := by
      have h2 : HasDerivAt (fun t : ℝ => -(t : ℂ) ^ 2 / 2) (-(2 * (ξ : ℂ) ^ 1 * 1) / 2) ξ :=
        ((h0.pow 2).neg).div_const 2
      have h2' : -(2 * (ξ : ℂ) ^ 1 * 1) / 2 = -(ξ : ℂ) := by ring
      rwa [h2'] at h2
    have hce := hd.cexp
    rw [mul_comm] at hce
    exact hce
  have huv' : Integrable (u * v') := by
    have heq : u * v' = fun ξ : ℝ => Complex.I * ((Complex.I * ξ) ^ (n + 2) * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x)) := by
      ext ξ
      simp only [Pi.mul_apply, u, v']
      have hexp_mul : Complex.exp (-Complex.I * ξ * x) * Complex.exp (-(ξ : ℂ) ^ 2 / 2) =
          Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x) := by
        rw [← Complex.exp_add]; ring_nf
      calc (Complex.I * ξ) ^ (n + 1) * Complex.exp (-Complex.I * ξ * x) * (-ξ * Complex.exp (-(ξ : ℂ) ^ 2 / 2))
          = -((Complex.I * ξ) ^ (n + 1) * ξ * (Complex.exp (-Complex.I * ξ * x) * Complex.exp (-(ξ : ℂ) ^ 2 / 2))) := by ring
        _ = (Complex.I * Complex.I) * ((Complex.I * ξ) ^ (n + 1) * ξ *
              Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x)) := by
            rw [hexp_mul, Complex.I_mul_I, neg_one_mul]
        _ = Complex.I * ((Complex.I * ξ) ^ (n + 2) * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x)) := by
            rw [pow_succ]; ring
    rw [heq]
    simpa using (integrable_fourierHermite_integrand (n + 2) x).const_mul Complex.I
  have hu'v : Integrable (u' * v) := by
    have heq : u' * v = fun ξ : ℝ =>
        ((n + 1 : ℂ) * Complex.I) * ((Complex.I * ξ) ^ n * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x)) +
        (-Complex.I * x) * ((Complex.I * ξ) ^ (n + 1) * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x)) := by
      ext ξ
      simp only [Pi.mul_apply, u', v]
      have h1 : -Complex.I * ξ * x + -(ξ : ℂ) ^ 2 / 2 = -(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x := by ring
      rw [mul_assoc, ← Complex.exp_add, h1]
      ring
    rw [heq]
    exact ((integrable_fourierHermite_integrand n x).const_mul _).add
      ((integrable_fourierHermite_integrand (n + 1) x).const_mul _)
  have huv : Integrable (u * v) := by
    have heq : u * v = fun ξ : ℝ => (Complex.I * ξ) ^ (n + 1) * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x) := by
      ext ξ
      simp only [Pi.mul_apply, u, v, mul_assoc, ← Complex.exp_add]
      ring_nf
    rw [heq]
    exact integrable_fourierHermite_integrand (n + 1) x
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  have hlhs : ∫ ξ : ℝ, (Complex.I * ξ) ^ (n + 2) * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x) =
      -Complex.I * ∫ ξ : ℝ, (u * v') ξ := by
    rw [← integral_const_mul]
    congr 1; ext ξ
    simp only [Pi.mul_apply, u, v']
    have hexp_mul : Complex.exp (-Complex.I * ξ * x) * Complex.exp (-(ξ : ℂ) ^ 2 / 2) =
        Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x) := by
      rw [← Complex.exp_add]; ring_nf
    calc (Complex.I * ξ) ^ (n + 2) * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x)
        = (Complex.I * ξ) ^ (n + 1) * (Complex.I * ξ) * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x) := by
          rw [pow_succ]
      _ = -Complex.I * ((Complex.I * ξ) ^ (n + 1) * Complex.exp (-Complex.I * ξ * x) *
            (-ξ * Complex.exp (-(ξ : ℂ) ^ 2 / 2))) := by
          rw [← hexp_mul]; ring
  simp only [Pi.mul_apply] at hlhs
  rw [hlhs, hibp]
  have hrhs : -Complex.I * -∫ ξ : ℝ, u' ξ * v ξ = ∫ ξ : ℝ, Complex.I * ((u' * v) ξ) := by
    rw [neg_mul_neg, ← integral_const_mul]
    rfl
  rw [hrhs]
  have heq_rhs : (fun ξ : ℝ => Complex.I * ((u' * v) ξ)) =
      (fun ξ : ℝ => (x : ℂ) * ((Complex.I * ξ) ^ (n + 1) * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x)) -
        (n + 1 : ℂ) * ((Complex.I * ξ) ^ n * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x))) := by
    ext ξ
    simp only [Pi.mul_apply, u', v]
    have h1 : -Complex.I * ξ * x + -(ξ : ℂ) ^ 2 / 2 = -(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x := by ring
    rw [mul_assoc, ← Complex.exp_add, h1]
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((n + 1 : ℂ) * (Complex.I * ξ) ^ n - x * (Complex.I * ξ) ^ (n + 1)) *
      Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x) * hII
  rw [heq_rhs, integral_sub ((integrable_fourierHermite_integrand (n + 1) x).const_mul _)
      ((integrable_fourierHermite_integrand n x).const_mul _),
    integral_const_mul, integral_const_mul]

lemma hermite_mul_gaussian_eq_fourier (n : ℕ) (x : ℝ) :
    (Polynomial.aeval x (Polynomial.hermite n) : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2) =
      (1 / Real.sqrt (2 * Real.pi) : ℂ) * fourierHermite n x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [fourierHermite_zero]
      simp only [Polynomial.hermite_zero, map_one, Complex.ofReal_one, one_mul]
      have hne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
      rw [← mul_assoc, one_div_mul_cancel hne, one_mul]
    · rw [fourierHermite_one, mul_left_comm, ← ih 0 (by omega)]
      simp only [Nat.zero_add, Polynomial.hermite_one, Polynomial.hermite_zero, map_one,
        Complex.ofReal_one, one_mul, mul_one, Polynomial.aeval_X]
    · rw [fourierHermite_succ_succ, mul_sub, mul_left_comm _ (x : ℂ), mul_left_comm _ (n + 1 : ℂ),
        ← ih (n + 1) (by omega), ← ih n (by omega)]
      have hrec : Polynomial.aeval x (Polynomial.hermite (n + 2)) =
          x * Polynomial.aeval x (Polynomial.hermite (n + 1)) -
            (n + 1 : ℝ) * Polynomial.aeval x (Polynomial.hermite n) := by
        rw [Polynomial.hermite_succ (n + 1), map_sub, map_mul, Polynomial.aeval_X,
          hermite_derivative_eq, map_mul, Polynomial.aeval_C]
        norm_cast
      rw [hrec]
      push_cast
      ring

lemma hermite_odd_mul_gaussian_eq_sin_integral (m : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) * Real.exp (-(x ^ 2 / 2)) =
      (-1 : ℝ) ^ m * Real.sqrt (2 / Real.pi) *
        ∫ ξ in Ioi (0 : ℝ), ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) * Real.sin (ξ * x) := by
  have h := congr_arg Complex.re (hermite_mul_gaussian_eq_fourier (2 * m + 1) x)
  have hlhs : ((Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) : ℂ) *
      Complex.exp (-(x : ℂ) ^ 2 / 2)).re =
      Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) * Real.exp (-(x ^ 2 / 2)) := by
    have hexp : Complex.exp (-(x : ℂ) ^ 2 / 2) = ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
      rw [show -(x : ℂ) ^ 2 / 2 = ((-(x ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    rw [hexp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs] at h
  have hrhs : ((1 / Real.sqrt (2 * Real.pi) : ℂ) * fourierHermite (2 * m + 1) x).re =
      (1 / Real.sqrt (2 * Real.pi)) *
        ∫ ξ : ℝ, ((-1 : ℝ) ^ m * ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) * Real.sin (ξ * x)) := by
    have hconst : (1 / Real.sqrt (2 * Real.pi) : ℂ) = ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hconst, Complex.re_ofReal_mul]
    congr 1
    unfold fourierHermite
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
      (integrable_fourierHermite_integrand (2 * m + 1) x)]
    congr 1; ext ξ
    rw [Complex.reCLM_apply]
    have hI : (Complex.I * ξ) ^ (2 * m + 1) =
        (((-1 : ℝ) ^ m * ξ ^ (2 * m + 1) : ℝ) : ℂ) * Complex.I := by
      rw [mul_pow, pow_add, pow_one, pow_mul, Complex.I_sq]
      push_cast; ring
    have hexp : Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x) =
        ((Real.exp (-(ξ ^ 2 / 2)) : ℝ) : ℂ) *
          (Real.cos (ξ * x) - Complex.I * Real.sin (ξ * x)) := by
      rw [sub_eq_add_neg, Complex.exp_add]
      congr 1
      · rw [show -(ξ : ℂ) ^ 2 / 2 = ((-(ξ ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
      · have : -(Complex.I * (ξ : ℂ) * x) = ((-(ξ * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
    have hprod : (Complex.I * ξ) ^ (2 * m + 1) * Complex.exp (-(ξ : ℂ) ^ 2 / 2 - Complex.I * ξ * x) =
        (((-1 : ℝ) ^ m * ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) * Real.sin (ξ * x) : ℝ) : ℂ) +
        (((-1 : ℝ) ^ m * ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) * Real.cos (ξ * x) : ℝ) : ℂ) * Complex.I := by
      rw [hI, hexp]
      simp only [Complex.ofReal_mul]
      calc ((↑((-1 : ℝ) ^ m) * ↑(ξ ^ (2 * m + 1))) * Complex.I) *
            (↑(Real.exp (-(ξ ^ 2 / 2))) * (↑(Real.cos (ξ * x)) - Complex.I * ↑(Real.sin (ξ * x))))
          = ↑((-1 : ℝ) ^ m) * ↑(ξ ^ (2 * m + 1)) * ↑(Real.exp (-(ξ ^ 2 / 2))) *
              (-(Complex.I * Complex.I) * ↑(Real.sin (ξ * x))) +
            ↑((-1 : ℝ) ^ m) * ↑(ξ ^ (2 * m + 1)) * ↑(Real.exp (-(ξ ^ 2 / 2))) *
              ↑(Real.cos (ξ * x)) * Complex.I := by ring
        _ = ↑((-1 : ℝ) ^ m) * ↑(ξ ^ (2 * m + 1)) * ↑(Real.exp (-(ξ ^ 2 / 2))) * ↑(Real.sin (ξ * x)) +
            ↑((-1 : ℝ) ^ m) * ↑(ξ ^ (2 * m + 1)) * ↑(Real.exp (-(ξ ^ 2 / 2))) * ↑(Real.cos (ξ * x)) * Complex.I := by
          rw [Complex.I_mul_I, neg_neg, one_mul]
    rw [hprod]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [hrhs] at h
  have hint_even : ∫ ξ : ℝ, ((-1 : ℝ) ^ m * ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) * Real.sin (ξ * x)) =
      2 * (-1 : ℝ) ^ m * ∫ ξ in Ioi (0 : ℝ), ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) * Real.sin (ξ * x) := by
    have hpull : (fun ξ : ℝ => (-1 : ℝ) ^ m * ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) * Real.sin (ξ * x)) =
        (fun ξ : ℝ => (-1 : ℝ) ^ m * (ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) * Real.sin (ξ * x))) := by
      ext ξ; ring
    rw [hpull, integral_const_mul]
    set g : ℝ → ℝ := fun ξ => ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) * Real.sin (ξ * x)
    have hg_even : ∀ ξ : ℝ, g (-ξ) = g ξ := by
      intro ξ
      simp only [g, neg_sq, neg_mul, Real.sin_neg]
      rw [neg_pow, show (-1 : ℝ) ^ (2 * m + 1) = -1 by simp [pow_add, pow_mul]]
      ring
    have hg_int : Integrable g := by
      refine (integrable_abs_pow_mul_exp_neg_mul_sq (2 * m + 1) (by norm_num : (0 : ℝ) < 1 / 2)).mono'
        (by fun_prop) (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      calc |ξ| ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) * |Real.sin (ξ * x)|
          ≤ |ξ| ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) * 1 := by
            gcongr; exact Real.abs_sin_le_one _
        _ = |ξ| ^ (2 * m + 1) * Real.exp (-(1 / 2 : ℝ) * ξ ^ 2) := by
            rw [mul_one, show -(ξ ^ 2 / 2) = -(1 / 2 : ℝ) * ξ ^ 2 by ring]
    have hsplit : ∫ ξ : ℝ, g ξ = (∫ ξ in Iic (0 : ℝ), g ξ) + ∫ ξ in Ioi (0 : ℝ), g ξ := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn,
        Iic_union_Ioi, Measure.restrict_univ]
    have hiic : ∫ ξ in Iic (0 : ℝ), g ξ = ∫ ξ in Ioi (0 : ℝ), g ξ := by
      simpa [g, hg_even] using (integral_comp_neg_Ioi 0 g).symm
    rw [hsplit, hiic]
    ring
  rw [hint_even] at h
  have hsqrt : (1 / Real.sqrt (2 * Real.pi)) * 2 = Real.sqrt (2 / Real.pi) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith [hsq]
  rw [h]
  calc (1 / Real.sqrt (2 * Real.pi)) * (2 * (-1 : ℝ) ^ m *
        ∫ ξ in Ioi (0 : ℝ), ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) * Real.sin (ξ * x))
      = (-1 : ℝ) ^ m * ((1 / Real.sqrt (2 * Real.pi)) * 2) *
          ∫ ξ in Ioi (0 : ℝ), ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) * Real.sin (ξ * x) := by ring
    _ = (-1 : ℝ) ^ m * Real.sqrt (2 / Real.pi) *
          ∫ ξ in Ioi (0 : ℝ), ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) * Real.sin (ξ * x) := by rw [hsqrt]

lemma integrable_hermite_mul_gaussian (n : ℕ) :
    Integrable (fun x : ℝ => Polynomial.aeval x (Polynomial.hermite n) * Real.exp (-(x ^ 2 / 2))) := by
  have hbound : ∃ C : ℝ, ∀ x : ℝ,
      ‖Polynomial.aeval x (Polynomial.hermite n) * Real.exp (-(x ^ 2 / 2))‖ ≤
        C * ((|x| + 1) ^ n * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    let C : ℝ := ∑ k ∈ (Polynomial.hermite n).support, |((Polynomial.hermite n).coeff k : ℝ)|
    refine ⟨C, fun x => ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hpoly : |Polynomial.aeval x (Polynomial.hermite n)| ≤ C * (|x| + 1) ^ n := by
      simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      calc |∑ k ∈ (Polynomial.hermite n).support, ((Polynomial.hermite n).coeff k : ℝ) * x ^ k|
          ≤ ∑ k ∈ (Polynomial.hermite n).support, |((Polynomial.hermite n).coeff k : ℝ) * x ^ k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ (Polynomial.hermite n).support, |((Polynomial.hermite n).coeff k : ℝ)| * (|x| + 1) ^ n := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul, abs_pow]
            have hk_le : k ≤ n := by
              have hdeg := Polynomial.le_natDegree_of_mem_supp _ hk
              rwa [Polynomial.natDegree_hermite] at hdeg
            gcongr
            exact (pow_le_pow_left₀ (abs_nonneg x) (by linarith) k).trans
              (pow_le_pow_right₀ (by linarith [abs_nonneg x]) hk_le)
        _ = C * (|x| + 1) ^ n := (Finset.sum_mul _ _ _).symm
    have hexp : Real.exp (-(x ^ 2 / 2)) = Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by ring_nf
    rw [hexp]
    exact (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-(1 / 2 : ℝ) * x ^ 2)).le).trans_eq (mul_assoc _ _ _)
  obtain ⟨C, hC⟩ := hbound
  have hint_pow : ∀ k : ℕ, Integrable (fun x : ℝ => (|x| + 1) ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    intro k
    have hexp : (fun x : ℝ => (|x| + 1) ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
        (fun x : ℝ => ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℝ)) * (|x| ^ j * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) := by
      ext x
      rw [add_pow]
      simp only [one_pow, mul_one]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hexp]
    refine integrable_finset_sum _ fun j _ =>
      (integrable_abs_pow_mul_exp_neg_mul_sq j (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  exact ((hint_pow n).const_mul C).mono' (by fun_prop) (Eventually.of_forall hC)

lemma integral_hermite_odd_mul_gaussian_sin (m : ℕ) (ξ : ℝ) :
    ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) * Real.exp (-(x ^ 2 / 2)) * Real.sin (ξ * x) =
      (-1 : ℝ) ^ m * Real.sqrt (2 * Real.pi) * ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) := by
  have hC : ∀ n : ℕ,
      ∫ x : ℝ, (Polynomial.aeval x (Polynomial.hermite n) : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2 + Complex.I * ξ * x) =
        (Complex.I * ξ) ^ n * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(ξ : ℂ) ^ 2 / 2) := by
    intro n
    induction n with
    | zero =>
      simp only [Polynomial.hermite_zero, map_one, Complex.ofReal_one, one_mul, pow_zero]
      have heq : (fun x : ℝ => Complex.exp (-(x : ℂ) ^ 2 / 2 + Complex.I * ξ * x)) =
          (fun x : ℝ => Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2 + (Complex.I * ξ) * x + 0)) := by
        ext x; congr 1; ring
      rw [heq, integral_cexp_quadratic (by norm_num : (-(1 / 2 : ℂ)).re < 0)]
      have h1 : (Real.pi : ℂ) / -(-(1 / 2 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
      have h2 : ((2 * Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
      have h3 : (0 : ℂ) - (Complex.I * ξ) ^ 2 / (4 * -(1 / 2 : ℂ)) = -(ξ : ℂ) ^ 2 / 2 := by
        rw [mul_pow, Complex.I_sq]; ring
      rw [h1, h2, h3]
    | succ n ih =>
      let u : ℝ → ℂ := fun x => (Polynomial.aeval x (Polynomial.hermite n) : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2)
      let u' : ℝ → ℂ := fun x => -(Polynomial.aeval x (Polynomial.hermite (n + 1)) : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2)
      let v : ℝ → ℂ := fun x => Complex.exp (Complex.I * ξ * x)
      let v' : ℝ → ℂ := fun x => (Complex.I * ξ) * Complex.exp (Complex.I * ξ * x)
      have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := by
        intro x _
        have hdr : HasDerivAt (fun y : ℝ => Polynomial.aeval y (Polynomial.hermite n) * Real.exp (-(y ^ 2 / 2)))
            (-(Polynomial.aeval x (Polynomial.hermite (n + 1)) * Real.exp (-(x ^ 2 / 2)))) x := by
          have h1 := hermite_succ_aeval_mul_gaussian n x
          have h2 : HasDerivAt (fun y : ℝ => Polynomial.aeval y (Polynomial.hermite n) * Real.exp (-(y ^ 2 / 2)))
              (deriv (fun y : ℝ => Polynomial.aeval y (Polynomial.hermite n) * Real.exp (-(y ^ 2 / 2))) x) x :=
            ((Polynomial.differentiable_aeval (Polynomial.hermite n) x).mul
              ((((differentiableAt_id).pow 2).div_const 2).neg.exp)).hasDerivAt
          have h3 : -(Polynomial.aeval x (Polynomial.hermite (n + 1)) * Real.exp (-(x ^ 2 / 2))) =
              deriv (fun y : ℝ => Polynomial.aeval y (Polynomial.hermite n) * Real.exp (-(y ^ 2 / 2))) x := by
            linarith
          rw [h3]
          exact h2
        have hdc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdr
        have hu_eq : (Complex.ofRealCLM ∘ fun y : ℝ => Polynomial.aeval y (Polynomial.hermite n) * Real.exp (-(y ^ 2 / 2))) = u := by
          ext y
          change ((Polynomial.aeval y (Polynomial.hermite n) * Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) = _
          dsimp only [u]
          push_cast
          rw [neg_div]
        have hu'_eq : Complex.ofRealCLM (-(Polynomial.aeval x (Polynomial.hermite (n + 1)) * Real.exp (-(x ^ 2 / 2)))) = u' x := by
          change ((-(Polynomial.aeval x (Polynomial.hermite (n + 1)) * Real.exp (-(x ^ 2 / 2))) : ℝ) : ℂ) = _
          dsimp only [u']
          push_cast
          rw [neg_mul, neg_div]
        rw [← hu_eq, ← hu'_eq]
        exact hdc
      have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := by
        intro x _
        have hlin : HasDerivAt (fun y : ℝ => Complex.I * ξ * (y : ℂ)) (Complex.I * ξ) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * ξ)
        simpa [v, v', mul_comm] using hlin.cexp
      have huv_int : ∀ k : ℕ, Integrable (fun x : ℝ =>
          (Polynomial.aeval x (Polynomial.hermite k) : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2 + Complex.I * ξ * x)) := by
        intro k
        refine (integrable_hermite_mul_gaussian k).norm.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        have hre : (-(x : ℂ) ^ 2 / 2 + Complex.I * ξ * x).re = -(x ^ 2 / 2) := by
          rw [show -(x : ℂ) ^ 2 / 2 + Complex.I * (ξ : ℂ) * (x : ℂ) =
              ((-(x ^ 2 / 2) : ℝ) : ℂ) + ((ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          ring
        rw [hre]
      have huv' : Integrable (u * v') := by
        have heq : u * v' = fun x : ℝ => (Complex.I * ξ) *
            ((Polynomial.aeval x (Polynomial.hermite n) : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2 + Complex.I * ξ * x)) := by
          ext x; simp only [Pi.mul_apply, u, v']; rw [mul_assoc, mul_left_comm (Complex.exp _), ← Complex.exp_add]; ring
        rw [heq]; exact (huv_int n).const_mul _
      have hu'v : Integrable (u' * v) := by
        have heq : u' * v = fun x : ℝ => -((Polynomial.aeval x (Polynomial.hermite (n + 1)) : ℂ) *
            Complex.exp (-(x : ℂ) ^ 2 / 2 + Complex.I * ξ * x)) := by
          ext x; simp only [Pi.mul_apply, u', v]; rw [mul_assoc, ← Complex.exp_add]; ring
        rw [heq]; exact (huv_int (n + 1)).neg
      have huv : Integrable (u * v) := by
        have heq : u * v = fun x : ℝ => (Polynomial.aeval x (Polynomial.hermite n) : ℂ) *
            Complex.exp (-(x : ℂ) ^ 2 / 2 + Complex.I * ξ * x) := by
          ext x; simp only [Pi.mul_apply, u, v]; rw [mul_assoc, ← Complex.exp_add]
        rw [heq]; exact huv_int n
      have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
      have hLHS : ∫ x : ℝ, (Polynomial.aeval x (Polynomial.hermite (n + 1)) : ℂ) *
          Complex.exp (-(x : ℂ) ^ 2 / 2 + Complex.I * ξ * x) = -∫ x : ℝ, u' x * v x := by
        rw [← integral_neg]; congr 1; ext x
        simp only [u', v]
        rw [mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
        ring
      rw [hLHS, ← hibp]
      have hRHS : ∫ x : ℝ, u x * v' x = (Complex.I * ξ) *
          ∫ x : ℝ, (Polynomial.aeval x (Polynomial.hermite n) : ℂ) *
            Complex.exp (-(x : ℂ) ^ 2 / 2 + Complex.I * ξ * x) := by
        rw [← integral_const_mul]; congr 1; ext x
        simp only [u, v']; rw [mul_assoc, mul_left_comm (Complex.exp _), ← Complex.exp_add]; ring
      rw [hRHS, ih, pow_succ']
      ring
  have him := congr_arg Complex.im (hC (2 * m + 1))
  have hlhs : (∫ x : ℝ, (Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) : ℂ) *
      Complex.exp (-(x : ℂ) ^ 2 / 2 + Complex.I * ξ * x)).im =
      ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) * Real.exp (-(x ^ 2 / 2)) * Real.sin (ξ * x) := by
    have hint : Integrable (fun x : ℝ => (Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) : ℂ) *
        Complex.exp (-(x : ℂ) ^ 2 / 2 + Complex.I * ξ * x)) := by
      refine (integrable_hermite_mul_gaussian (2 * m + 1)).norm.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      have hre : (-(x : ℂ) ^ 2 / 2 + Complex.I * ξ * x).re = -(x ^ 2 / 2) := by
        rw [show -(x : ℂ) ^ 2 / 2 + Complex.I * (ξ : ℂ) * (x : ℂ) =
            ((-(x ^ 2 / 2) : ℝ) : ℂ) + ((ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [hre]
    rw [← RCLike.im_to_complex, ← integral_im hint]
    congr 1; ext x
    have hre1 : -(x : ℂ) ^ 2 / 2 = ((-(x ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
    have hexp_r : Complex.exp ((-(x ^ 2 / 2) : ℝ) : ℂ) = (Real.exp (-(x ^ 2 / 2)) : ℂ) := (Complex.ofReal_exp _).symm
    have him1 : Complex.I * (ξ : ℂ) * x = ((ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.exp_add, hre1, hexp_r, him1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [RCLike.im_to_complex, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hlhs] at him
  rw [him]
  have hI : (Complex.I * ξ) ^ (2 * m + 1) * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(ξ : ℂ) ^ 2 / 2) =
      Complex.I * (((-1 : ℝ) ^ m * Real.sqrt (2 * Real.pi) * ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) : ℝ) : ℂ) := by
    have hre1 : -(ξ : ℂ) ^ 2 / 2 = ((-(ξ ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
    have hexp_r : Complex.exp ((-(ξ ^ 2 / 2) : ℝ) : ℂ) = (Real.exp (-(ξ ^ 2 / 2)) : ℂ) := (Complex.ofReal_exp _).symm
    rw [mul_pow, pow_add, pow_one, pow_mul, Complex.I_sq, hre1, hexp_r]
    push_cast
    ring
  rw [hI]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, add_zero, zero_add]

/-! ### Section 3: Partial fractions and integral representation of tanh -/

set_option maxHeartbeats 800000 in
lemma tanh_tsum_rep {x : ℝ} (hx : 0 < x) :
    Real.tanh x = ∑' k : ℕ, 2 * x / (x ^ 2 + Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) := by
  let z : ℂ := Complex.I * ((x / Real.pi : ℝ) : ℂ)
  have hz_mem : z ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have him := congr_arg Complex.im hn
    simp only [Complex.intCast_im, z, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add] at him
    exact (div_pos hx Real.pi_pos).ne' him.symm
  have h2z_mem : 2 * z ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have him := congr_arg Complex.im hn
    simp only [Complex.intCast_im, z, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, one_mul, zero_add, add_zero] at him
    exact (mul_pos two_pos (div_pos hx Real.pi_pos)).ne' him.symm
  have hcot1 := cot_series_rep' hz_mem
  have hcot2 := cot_series_rep' h2z_mem
  have hs2 := summable_cotTerm h2z_mem
  have hdiff : (Real.pi : ℂ) * Complex.cot (Real.pi * z) - 1 / z -
      2 * ((Real.pi : ℂ) * Complex.cot (Real.pi * (2 * z)) - 1 / (2 * z)) =
      (Real.pi : ℂ) * Complex.tan (Real.pi * z) := by
    have hsin1 : Complex.sin (Real.pi * z) ≠ 0 := sin_pi_mul_ne_zero hz_mem
    have hsin2 : Complex.sin (Real.pi * (2 * z)) ≠ 0 := sin_pi_mul_ne_zero h2z_mem
    have hcos1 : Complex.cos (Real.pi * z) ≠ 0 := by
      intro hc
      have h2 := Complex.sin_two_mul (Real.pi * z)
      rw [show 2 * (Real.pi * z) = Real.pi * (2 * z) by ring] at h2
      rw [hc, mul_zero] at h2
      exact hsin2 h2
    have htrig : Complex.cot (Real.pi * z) - 2 * Complex.cot (Real.pi * (2 * z)) =
        Complex.tan (Real.pi * z) := by
      rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos]
      rw [show Real.pi * (2 * z) = 2 * (Real.pi * z) by ring, Complex.sin_two_mul, Complex.cos_two_mul]
      have hsq : Complex.sin (Real.pi * z) ^ 2 + Complex.cos (Real.pi * z) ^ 2 = 1 :=
        Complex.sin_sq_add_cos_sq _
      field_simp
      rw [← hsq]; ring
    have hz0 : z ≠ 0 := Complex.integerComplement.ne_zero hz_mem
    calc (Real.pi : ℂ) * Complex.cot (Real.pi * z) - 1 / z -
          2 * ((Real.pi : ℂ) * Complex.cot (Real.pi * (2 * z)) - 1 / (2 * z))
        = (Real.pi : ℂ) * (Complex.cot (Real.pi * z) - 2 * Complex.cot (Real.pi * (2 * z))) := by
          field_simp; ring
      _ = (Real.pi : ℂ) * Complex.tan (Real.pi * z) := by rw [htrig]
  rw [hcot1, hcot2] at hdiff
  have hs2_mul : Summable (fun n : ℕ => 2 * (1 / (2 * z - (n + 1)) + 1 / (2 * z + (n + 1)))) :=
    hs2.mul_left 2
  let g : ℕ → ℂ := fun n => 2 * (1 / (2 * z - (n + 1)) + 1 / (2 * z + (n + 1)))
  have hg_even : Summable (fun k : ℕ => g (2 * k)) :=
    hs2_mul.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hg_odd : Summable (fun k : ℕ => g (2 * k + 1)) :=
    hs2_mul.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hsplit_g := tsum_even_add_odd (f := g) hg_even hg_odd
  have hsplit : 2 * ∑' n : ℕ, (1 / (2 * z - (n + 1)) + 1 / (2 * z + (n + 1))) =
      (∑' k : ℕ, 2 * (1 / (2 * z - (2 * k + 1)) + 1 / (2 * z + (2 * k + 1)))) +
      (∑' k : ℕ, 2 * (1 / (2 * z - (2 * k + 1 + 1)) + 1 / (2 * z + (2 * k + 1 + 1)))) := by
    rw [← tsum_mul_left]
    change ∑' n : ℕ, g n = _
    rw [← hsplit_g]
    congr 1
    · refine tsum_congr fun k => ?_; dsimp [g]; push_cast; rfl
    · refine tsum_congr fun k => ?_; dsimp [g]; push_cast; ring
  have hcancel : (∑' n : ℕ, (1 / (z - (n + 1)) + 1 / (z + (n + 1)))) -
      (∑' k : ℕ, 2 * (1 / (2 * z - (2 * k + 1 + 1)) + 1 / (2 * z + (2 * k + 1 + 1)))) = 0 := by
    have hterm : ∀ k : ℕ, 2 * (1 / (2 * z - (2 * k + 1 + 1)) + 1 / (2 * z + (2 * k + 1 + 1))) =
        (1 / (z - (k + 1)) + 1 / (z + (k + 1))) := by
      intro k
      have h1 : z - (k + 1 : ℂ) ≠ 0 := by
        simpa [sub_eq_add_neg] using Complex.integerComplement_add_ne_zero hz_mem (-(k + 1 : ℤ))
      have h2 : z + (k + 1 : ℂ) ≠ 0 := by
        simpa using Complex.integerComplement_add_ne_zero hz_mem ((k : ℤ) + 1)
      have h3 : 2 * z - (2 * (k : ℂ) + 1 + 1) = 2 * (z - (k + 1)) := by ring
      have h4 : 2 * z + (2 * (k : ℂ) + 1 + 1) = 2 * (z + (k + 1)) := by ring
      rw [h3, h4]
      field_simp
    simp_rw [hterm, sub_self]
  have htan_sum : (Real.pi : ℂ) * Complex.tan (Real.pi * z) =
      ∑' k : ℕ, -(2 * (1 / (2 * z - (2 * k + 1)) + 1 / (2 * z + (2 * k + 1)))) := by
    rw [← hdiff, hsplit]
    have : (∑' n : ℕ, (1 / (z - (n + 1)) + 1 / (z + (n + 1)))) -
        ((∑' k : ℕ, 2 * (1 / (2 * z - (2 * k + 1)) + 1 / (2 * z + (2 * k + 1)))) +
        (∑' k : ℕ, 2 * (1 / (2 * z - (2 * k + 1 + 1)) + 1 / (2 * z + (2 * k + 1 + 1))))) =
        -(∑' k : ℕ, 2 * (1 / (2 * z - (2 * k + 1)) + 1 / (2 * z + (2 * k + 1)))) +
        ((∑' n : ℕ, (1 / (z - (n + 1)) + 1 / (z + (n + 1)))) -
        (∑' k : ℕ, 2 * (1 / (2 * z - (2 * k + 1 + 1)) + 1 / (2 * z + (2 * k + 1 + 1))))) := by ring
    rw [this, hcancel, add_zero, ← tsum_neg]
  have htan_lhs : (Real.pi : ℂ) * Complex.tan (Real.pi * z) =
      Complex.I * ((Real.pi * Real.tanh x : ℝ) : ℂ) := by
    have hpz : Real.pi * z = (x : ℂ) * Complex.I := by
      simp only [z]; push_cast; field_simp
    rw [hpz, Complex.tan_mul_I, ← Complex.ofReal_tanh]
    push_cast; ring
  have hterm_rhs : ∀ k : ℕ,
      -(2 * (1 / (2 * z - (2 * (k : ℂ) + 1)) + 1 / (2 * z + (2 * (k : ℂ) + 1)))) =
        Complex.I * (((Real.pi * (2 * x / (x ^ 2 + Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) : ℝ)) : ℂ) := by
    intro k
    have hz_val : 2 * z = Complex.I * ((2 * x / Real.pi : ℝ) : ℂ) := by
      simp only [z]; push_cast; ring
    have hden1' : 2 * Complex.I * x - Real.pi * (2 * (k : ℂ) + 1) ≠ 0 := by
      intro h0
      have him := congr_arg Complex.im h0
      simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.natCast_im, Complex.one_im, Complex.zero_im] at him
      linarith
    have hden2' : 2 * Complex.I * x + Real.pi * (2 * (k : ℂ) + 1) ≠ 0 := by
      intro h0
      have him := congr_arg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_im, Complex.one_im, Complex.zero_im] at him
      linarith
    have hden3' : 2 ^ 2 * (x : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 * (2 * (k : ℂ) + 1) ^ 2 ≠ 0 := by
      have h := Complex.ofReal_ne_zero.mpr (by positivity :
        2 ^ 2 * x ^ 2 + Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2 ≠ 0)
      push_cast at h
      exact h
    have hden3 : (x : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 * ((k : ℂ) + 1 / 2) ^ 2 ≠ 0 := by
      have h := Complex.ofReal_ne_zero.mpr (by positivity :
        x ^ 2 + Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 ≠ 0)
      push_cast at h
      exact h
    rw [hz_val]
    push_cast
    have ha : Complex.I * (2 * (x : ℂ) / (Real.pi : ℂ)) - (2 * (k : ℂ) + 1) =
        (2 * Complex.I * (x : ℂ) - (Real.pi : ℂ) * (2 * (k : ℂ) + 1)) / (Real.pi : ℂ) := by
      field_simp
    have hb : Complex.I * (2 * (x : ℂ) / (Real.pi : ℂ)) + (2 * (k : ℂ) + 1) =
        (2 * Complex.I * (x : ℂ) + (Real.pi : ℂ) * (2 * (k : ℂ) + 1)) / (Real.pi : ℂ) := by
      field_simp
    have h1 : 1 / (Complex.I * (2 * (x : ℂ) / (Real.pi : ℂ)) - (2 * (k : ℂ) + 1)) +
        1 / (Complex.I * (2 * (x : ℂ) / (Real.pi : ℂ)) + (2 * (k : ℂ) + 1)) =
        (Real.pi : ℂ) * (1 / (2 * Complex.I * (x : ℂ) - (Real.pi : ℂ) * (2 * (k : ℂ) + 1)) +
          1 / (2 * Complex.I * (x : ℂ) + (Real.pi : ℂ) * (2 * (k : ℂ) + 1))) := by
      rw [ha, hb, one_div_div, one_div_div]
      ring
    have h2 : -(2 * (Real.pi * (1 / (2 * Complex.I * x - Real.pi * (2 * ↑k + 1)) +
        1 / (2 * Complex.I * x + Real.pi * (2 * ↑k + 1))))) =
        Complex.I * (Real.pi * (2 * x / (x ^ 2 + Real.pi ^ 2 * (↑k + 1 / 2) ^ 2))) := by
      rw [one_div_add_one_div hden1' hden2']
      have h4 : (x : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 * ((k : ℂ) + 1 / 2) ^ 2 =
          (2 ^ 2 * (x : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 * (2 * (k : ℂ) + 1) ^ 2) / 4 := by ring
      rw [h4]
      rw [show -(2 * ((Real.pi : ℂ) *
          (((2 * Complex.I * x - Real.pi * (2 * ↑k + 1)) + (2 * Complex.I * x + Real.pi * (2 * ↑k + 1))) /
            ((2 * Complex.I * x - Real.pi * (2 * ↑k + 1)) * (2 * Complex.I * x + Real.pi * (2 * ↑k + 1)))))) =
          (-2 * Real.pi * ((2 * Complex.I * x - Real.pi * (2 * ↑k + 1)) +
            (2 * Complex.I * x + Real.pi * (2 * ↑k + 1)))) /
          ((2 * Complex.I * x - Real.pi * (2 * ↑k + 1)) * (2 * Complex.I * x + Real.pi * (2 * ↑k + 1))) by ring]
      rw [show Complex.I * (Real.pi * (2 * x / ((2 ^ 2 * (x : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 * (2 * (k : ℂ) + 1) ^ 2) / 4))) =
          (8 * Complex.I * Real.pi * x) / (2 ^ 2 * (x : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 * (2 * (k : ℂ) + 1) ^ 2) by
          field_simp [hden3']; ring]
      rw [div_eq_div_iff (mul_ne_zero hden1' hden2') hden3']
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      ring_nf
      simp only [Complex.I_sq, hI3]
      ring
    rw [h1, h2]
  rw [htan_lhs] at htan_sum
  simp_rw [hterm_rhs] at htan_sum
  rw [tsum_mul_left, ← Complex.ofReal_tsum] at htan_sum
  have him := congr_arg Complex.im htan_sum
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add] at him
  rw [tsum_mul_left] at him
  exact mul_left_cancel₀ Real.pi_ne_zero him

lemma integral_sin_mul_exp_neg_Ioi (x : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ ξ in Ioi (0 : ℝ), Real.sin (ξ * x) * Real.exp (-c * ξ) = x / (x ^ 2 + c ^ 2) := by
  let a : ℂ := Complex.I * x - c
  have ha : a.re < 0 := by
    simp [a, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, hc]
  have hint := integrableOn_exp_mul_complex_Ioi ha 0
  have hval := integral_exp_mul_complex_Ioi ha 0
  have him := congr_arg Complex.im hval
  have hlhs : (∫ ξ in Ioi (0 : ℝ), Complex.exp (a * ξ)).im =
      ∫ ξ in Ioi (0 : ℝ), Real.sin (ξ * x) * Real.exp (-c * ξ) := by
    rw [← RCLike.im_to_complex, ← integral_im hint]
    congr 1; ext ξ
    have hae : a * ξ = ((-c * ξ : ℝ) : ℂ) + ((ξ * x : ℝ) : ℂ) * Complex.I := by
      simp only [a]; push_cast; ring
    have hexp_r : Complex.exp ((-c * ξ : ℝ) : ℂ) = (Real.exp (-c * ξ) : ℂ) := (Complex.ofReal_exp _).symm
    rw [hae, Complex.exp_add, hexp_r, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [RCLike.im_to_complex, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hlhs] at him
  rw [him]
  have ha0 : a ≠ 0 := by intro h; rw [h, Complex.zero_re] at ha; exact lt_irrefl 0 ha
  have hden : x ^ 2 + c ^ 2 ≠ 0 := by positivity
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hcalc : (-1 : ℂ) / a = (((c : ℝ) : ℂ) + Complex.I * x) / ((x ^ 2 + c ^ 2 : ℝ) : ℂ) := by
    have : ((x ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden
    field_simp
    simp only [a]
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring
  rw [hcalc, Complex.div_ofReal_im]
  simp

lemma integral_mul_exp_neg_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ ξ in Ioi (0 : ℝ), ξ * Real.exp (-c * ξ) = 1 / c ^ 2 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := c) (by norm_num) hc
  have heq : (fun ξ : ℝ => ξ ^ ((2 : ℝ) - 1) * Real.exp (-(c * ξ))) =
      (fun ξ : ℝ => ξ * Real.exp (-c * ξ)) := by
    ext ξ; norm_num
  rw [heq] at h
  rw [h, show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial, Nat.factorial_one,
    show ((1 : ℕ) : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  ring

lemma hasSum_inv_sinh (ξ : ℝ) (hξ : 0 < ξ) :
    HasSum (fun k : ℕ => 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) * ξ))
      (1 / Real.sinh (Real.pi * ξ / 2)) := by
  have hr : 0 ≤ Real.exp (-Real.pi * ξ) := (Real.exp_pos _).le
  have hr1 : Real.exp (-Real.pi * ξ) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hξ
  have hg := (hasSum_geometric_of_lt_one hr hr1).mul_left (2 * Real.exp (-(Real.pi * ξ / 2)))
  have hsum_val : 2 * Real.exp (-(Real.pi * ξ / 2)) * (1 - Real.exp (-Real.pi * ξ))⁻¹ =
      1 / Real.sinh (Real.pi * ξ / 2) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (Real.pi * ξ / 2) - Real.exp (-(Real.pi * ξ / 2)) =
        Real.exp (Real.pi * ξ / 2) * (1 - Real.exp (-Real.pi * ξ)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 1; congr 1; ring
    have h2 : Real.exp (Real.pi * ξ / 2) ≠ 0 := (Real.exp_pos _).ne'
    have h3 : 1 - Real.exp (-Real.pi * ξ) ≠ 0 := sub_ne_zero.mpr hr1.ne'
    rw [h1]
    field_simp
    rw [← Real.exp_add]
    simp
  rw [hsum_val] at hg
  refine hg.congr_fun fun k => ?_
  rw [← Real.exp_nat_mul, mul_assoc (2 : ℝ), ← Real.exp_add]
  congr 2; ring

lemma tanh_eq_integral_sin_div_sinh (x : ℝ) :
    Real.tanh x = ∫ ξ in Ioi (0 : ℝ), Real.sin (ξ * x) / Real.sinh (Real.pi * ξ / 2) := by
  wlog hx : 0 ≤ x
  · have h := this (-x) (by linarith)
    rw [tanh_neg] at h
    rw [neg_eq_iff_eq_neg.mp h, ← integral_neg]
    congr 1; ext ξ; simp [mul_neg, Real.sin_neg, neg_div]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.tanh_eq_sinh_div_cosh]
  rw [tanh_tsum_rep hx_pos]
  let F : ℕ → ℝ → ℝ := fun k ξ => 2 * Real.sin (ξ * x) * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) * ξ)
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioi 0) := by
    intro k
    have hc : 0 < Real.pi * ((k : ℝ) + 1 / 2) := by positivity
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul 2).mono'
      (by fun_prop) (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs]
    calc |F k ξ| = 2 * |Real.sin (ξ * x)| * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) * ξ) := by
          simp only [F, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)]
      _ ≤ 2 * 1 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) * ξ) := by
          gcongr; exact Real.abs_sin_le_one _
      _ = 2 * Real.exp (-(Real.pi * ((k : ℝ) + 1 / 2)) * ξ) := by ring_nf
  have hF_sum : Summable (fun k : ℕ => ∫ ξ in Ioi (0 : ℝ), ‖F k ξ‖) := by
    have hlim : Summable (fun k : ℕ => (2 * x / Real.pi ^ 2) * (1 / ((k : ℝ) + 1 / 2) ^ 2)) := by
      have hsub : Summable (fun k : ℕ => 4 / ((k : ℝ) + 1) ^ 2) :=
        (((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).mul_left 4).congr fun k => by
          simp [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hsub.mul_left (2 * x / Real.pi ^ 2))
      have hk1 : ((k : ℝ) + 1) / 2 ≤ (k : ℝ) + 1 / 2 := by linarith
      have hk2 : ((k : ℝ) + 1) ^ 2 / 4 ≤ ((k : ℝ) + 1 / 2) ^ 2 := by nlinarith
      have h1 : 1 / ((k : ℝ) + 1 / 2) ^ 2 ≤ 4 / ((k : ℝ) + 1) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun ξ => norm_nonneg _) ?_ hlim
    intro k
    have hc : 0 < Real.pi * ((k : ℝ) + 1 / 2) := by positivity
    have hle : ∀ ξ ∈ Ioi (0 : ℝ), ‖F k ξ‖ ≤ (2 * x) * (ξ * Real.exp (-(Real.pi * ((k : ℝ) + 1 / 2)) * ξ)) := by
      intro ξ hξ
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]
      have hsin : |Real.sin (ξ * x)| ≤ ξ * x := by
        calc |Real.sin (ξ * x)| ≤ |ξ * x| := abs_sin_le_abs' _
          _ = ξ * x := abs_of_pos (mul_pos hξ hx_pos)
      calc 2 * |Real.sin (ξ * x)| * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) * ξ)
          ≤ 2 * (ξ * x) * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) * ξ) := by gcongr
        _ = (2 * x) * (ξ * Real.exp (-(Real.pi * ((k : ℝ) + 1 / 2)) * ξ)) := by ring_nf
    have hint_bound : IntegrableOn (fun ξ : ℝ => (2 * x) * (ξ * Real.exp (-(Real.pi * ((k : ℝ) + 1 / 2)) * ξ))) (Ioi 0) := by
      have hexp_int : IntegrableOn (fun ξ : ℝ => (2 * x) * ((2 / (Real.pi * ((k : ℝ) + 1 / 2))) *
          Real.exp (-(Real.pi * ((k : ℝ) + 1 / 2) / 2) * ξ))) (Ioi 0) :=
        ((integrableOn_exp_mul_Ioi (by linarith : -(Real.pi * ((k : ℝ) + 1 / 2) / 2) < 0) 0).const_mul _).const_mul _
      refine hexp_int.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ => ?_)
      have hξ_pos : 0 < ξ := hξ
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have ht : Real.pi * ((k : ℝ) + 1 / 2) / 2 * ξ ≤ Real.exp (Real.pi * ((k : ℝ) + 1 / 2) / 2 * ξ) := by
        linarith [Real.add_one_lt_exp (show Real.pi * ((k : ℝ) + 1 / 2) / 2 * ξ ≠ 0 by positivity)]
      have h2 : ξ * Real.exp (-(Real.pi * ((k : ℝ) + 1 / 2)) * ξ) ≤
          (2 / (Real.pi * ((k : ℝ) + 1 / 2))) * Real.exp (-(Real.pi * ((k : ℝ) + 1 / 2) / 2) * ξ) := by
        rw [show -(Real.pi * ((k : ℝ) + 1 / 2)) * ξ = -(Real.pi * ((k : ℝ) + 1 / 2) / 2 * ξ) +
          (-(Real.pi * ((k : ℝ) + 1 / 2) / 2) * ξ) by ring, Real.exp_add, Real.exp_neg]
        have hpos_c : 0 < Real.pi * ((k : ℝ) + 1 / 2) / 2 := by positivity
        calc ξ * ((Real.exp (Real.pi * ((k : ℝ) + 1 / 2) / 2 * ξ))⁻¹ * Real.exp (-(Real.pi * ((k : ℝ) + 1 / 2) / 2) * ξ))
            ≤ ξ * ((Real.pi * ((k : ℝ) + 1 / 2) / 2 * ξ)⁻¹ * Real.exp (-(Real.pi * ((k : ℝ) + 1 / 2) / 2) * ξ)) := by
              gcongr
          _ = (2 / (Real.pi * ((k : ℝ) + 1 / 2))) * Real.exp (-(Real.pi * ((k : ℝ) + 1 / 2) / 2) * ξ) := by
              have hξne : ξ ≠ 0 := hξ.out.ne'
              field_simp
      gcongr
    calc ∫ ξ in Ioi (0 : ℝ), ‖F k ξ‖
        ≤ ∫ ξ in Ioi (0 : ℝ), (2 * x) * (ξ * Real.exp (-(Real.pi * ((k : ℝ) + 1 / 2)) * ξ)) :=
          setIntegral_mono_on ((hF_int k).norm) hint_bound measurableSet_Ioi hle
      _ = (2 * x) * ∫ ξ in Ioi (0 : ℝ), ξ * Real.exp (-(Real.pi * ((k : ℝ) + 1 / 2)) * ξ) :=
          integral_const_mul _ _
      _ = (2 * x) * (1 / (Real.pi * ((k : ℝ) + 1 / 2)) ^ 2) := by rw [integral_mul_exp_neg_Ioi hc]
      _ = (2 * x / Real.pi ^ 2) * (1 / ((k : ℝ) + 1 / 2) ^ 2) := by field_simp
  have htsum := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpoint : ∫ ξ in Ioi (0 : ℝ), (∑' k : ℕ, F k ξ) =
      ∫ ξ in Ioi (0 : ℝ), Real.sin (ξ * x) / Real.sinh (Real.pi * ξ / 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    have hsum := (hasSum_inv_sinh ξ hξ).mul_left (Real.sin (ξ * x))
    rw [div_eq_mul_inv, ← one_div, ← hsum.tsum_eq]
    congr 1; ext k; simp only [F]; ring
  rw [← hpoint, ← htsum]
  congr 1; ext k
  have hc : 0 < Real.pi * ((k : ℝ) + 1 / 2) := by positivity
  symm
  calc ∫ ξ in Ioi (0 : ℝ), F k ξ
      = 2 * ∫ ξ in Ioi (0 : ℝ), Real.sin (ξ * x) * Real.exp (-(Real.pi * ((k : ℝ) + 1 / 2)) * ξ) := by
        rw [← integral_const_mul]; congr 1; ext ξ; simp only [F]; ring_nf
    _ = 2 * (x / (x ^ 2 + (Real.pi * ((k : ℝ) + 1 / 2)) ^ 2)) := by
        rw [integral_sin_mul_exp_neg_Ioi x hc]
    _ = 2 * x / (x ^ 2 + Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) := by ring

lemma abs_sin_div_sinh_le (x ξ : ℝ) (hξ : 0 < ξ) :
    |Real.sin (ξ * x) / Real.sinh (Real.pi * ξ / 2)| ≤
      4 * Real.exp (Real.pi / 4) * (|x| + 1) * Real.exp (-(Real.pi / 4) * ξ) := by
  have hsinh_pos : 0 < Real.sinh (Real.pi * ξ / 2) := sinh_pos_of_pos (by positivity)
  rw [abs_div, abs_of_pos hsinh_pos]
  rcases le_or_gt ξ 1 with hξ1 | hξ1
  · have h1 : |Real.sin (ξ * x)| ≤ ξ * |x| := by
      calc |Real.sin (ξ * x)| ≤ |ξ * x| := abs_sin_le_abs' _
        _ = ξ * |x| := by rw [abs_mul, abs_of_pos hξ]
    have h2 : Real.pi * ξ / 2 ≤ Real.sinh (Real.pi * ξ / 2) := self_le_sinh (by positivity)
    have h3 : |Real.sin (ξ * x)| / Real.sinh (Real.pi * ξ / 2) ≤ |x| := by
      calc |Real.sin (ξ * x)| / Real.sinh (Real.pi * ξ / 2)
          ≤ (ξ * |x|) / (Real.pi * ξ / 2) := by gcongr
        _ = (2 / Real.pi) * |x| := by have hne := hξ.ne'; field_simp
        _ ≤ 1 * |x| := by
            gcongr
            rw [div_le_one Real.pi_pos]
            exact Real.two_le_pi
        _ = |x| := one_mul _
    have h4 : 1 ≤ Real.exp (Real.pi / 4) * Real.exp (-(Real.pi / 4) * ξ) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [Real.pi_pos]
    calc |Real.sin (ξ * x)| / Real.sinh (Real.pi * ξ / 2)
        ≤ |x| := h3
      _ ≤ (|x| + 1) * 1 := by linarith
      _ ≤ (|x| + 1) * (Real.exp (Real.pi / 4) * Real.exp (-(Real.pi / 4) * ξ)) := by gcongr
      _ ≤ 4 * Real.exp (Real.pi / 4) * (|x| + 1) * Real.exp (-(Real.pi / 4) * ξ) := by
          have hexp_pos : 0 ≤ Real.exp (Real.pi / 4) * Real.exp (-(Real.pi / 4) * ξ) := by positivity
          nlinarith [abs_nonneg x]
  · have hexp_ge : 2 ≤ Real.exp (Real.pi * ξ / 2) := by
      have hpi2 : 1 ≤ Real.pi * ξ / 2 := by nlinarith [Real.two_le_pi]
      linarith [Real.add_one_lt_exp (by linarith : Real.pi * ξ / 2 ≠ 0)]
    have hsinh_ge : Real.exp (Real.pi * ξ / 2) / 4 ≤ Real.sinh (Real.pi * ξ / 2) := by
      rw [Real.sinh_eq]
      have hneg : Real.exp (-(Real.pi * ξ / 2)) ≤ Real.exp (Real.pi * ξ / 2) / 2 := by
        rw [Real.exp_neg]
        have h1 : (Real.exp (Real.pi * ξ / 2))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ two_pos hexp_ge
        linarith
      linarith
    have hsin1 : |Real.sin (ξ * x)| ≤ 1 := Real.abs_sin_le_one _
    have hdiv : |Real.sin (ξ * x)| / Real.sinh (Real.pi * ξ / 2) ≤ 4 * Real.exp (-(Real.pi / 2) * ξ) := by
      calc |Real.sin (ξ * x)| / Real.sinh (Real.pi * ξ / 2)
          ≤ 1 / (Real.exp (Real.pi * ξ / 2) / 4) := by gcongr
        _ = 4 * Real.exp (-(Real.pi / 2) * ξ) := by
            rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
    have hexp_le : Real.exp (-(Real.pi / 2) * ξ) ≤ Real.exp (-(Real.pi / 4) * ξ) := by
      rw [Real.exp_le_exp]
      nlinarith [Real.pi_pos]
    have h1 : 1 ≤ Real.exp (Real.pi / 4) := by
      rw [Real.one_le_exp_iff]; positivity
    have h2 : 1 ≤ |x| + 1 := by linarith [abs_nonneg x]
    calc |Real.sin (ξ * x)| / Real.sinh (Real.pi * ξ / 2)
        ≤ 4 * Real.exp (-(Real.pi / 2) * ξ) := hdiv
      _ ≤ 4 * Real.exp (-(Real.pi / 4) * ξ) := by gcongr
      _ ≤ 4 * (Real.exp (Real.pi / 4) * (|x| + 1)) * Real.exp (-(Real.pi / 4) * ξ) := by
          have : 1 ≤ Real.exp (Real.pi / 4) * (|x| + 1) := one_le_mul_of_one_le_of_one_le h1 h2
          nlinarith [Real.exp_pos (-(Real.pi / 4) * ξ)]
      _ = 4 * Real.exp (Real.pi / 4) * (|x| + 1) * Real.exp (-(Real.pi / 4) * ξ) := by ring

/-! ### Section 4: Integral formulas for the Hermite coefficients -/

lemma coefficient_even_eq_zero (a : ℝ) (m : ℕ) : coefficient a (2 * m) = 0 := by
  unfold coefficient
  set f : ℝ → ℝ := fun x =>
    Polynomial.aeval x (Polynomial.hermite (2 * m)) * Real.exp (-a * x ^ 2) * Real.tanh x
  have hodd : ∀ x : ℝ, f (-x) = -f x := by
    intro x
    simp only [f, hermite_aeval_neg, tanh_neg, neg_sq]
    rw [pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
    ring
  have hint : ∫ x : ℝ, f x = 0 := by
    have h1 : ∫ x : ℝ, f (-x) = ∫ x : ℝ, f x := integral_neg_eq_self f volume
    have h2 : ∫ x : ℝ, f (-x) = -∫ x : ℝ, f x := by
      simp_rw [hodd]; exact integral_neg f
    linarith
  rw [hint, zero_div]

lemma integral_cos_mul_exp_neg_mul_sq (u : ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, Real.cos (u * x) * Real.exp (-b * x ^ 2) =
      Real.sqrt (Real.pi / b) * Real.exp (-(u ^ 2 / (4 * b))) := by
  have hc := integral_cexp_quadratic (b := -(b : ℂ)) (by simpa using hb) (Complex.I * u) 0
  have heq : (fun x : ℝ => Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2 + Complex.I * u * x + 0)) =
      (fun x : ℝ => ((Real.exp (-b * x ^ 2) : ℝ) : ℂ) * (Real.cos (u * x) + Complex.I * Real.sin (u * x))) := by
    ext x
    have hre1 : -(b : ℂ) * (x : ℂ) ^ 2 = ((-b * x ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hexp_r : Complex.exp ((-b * x ^ 2 : ℝ) : ℂ) = (Real.exp (-b * x ^ 2) : ℂ) := (Complex.ofReal_exp _).symm
    rw [add_zero, Complex.exp_add, hre1, hexp_r]
    congr 1
    have : Complex.I * (u : ℂ) * x = ((u * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hint : Integrable (fun x : ℝ => Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2 + Complex.I * u * x + 0)) :=
    integrable_cexp_quadratic' (by simpa using hb) (Complex.I * u) 0
  have hre := congr_arg Complex.re hc
  rw [← RCLike.re_to_complex, ← integral_re hint] at hre
  have hlhs : (∫ x : ℝ, RCLike.re (Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2 + Complex.I * u * x + 0))) =
      ∫ x : ℝ, Real.cos (u * x) * Real.exp (-b * x ^ 2) := by
    congr 1; ext x
    have heq_x := congr_fun heq x
    rw [heq_x, RCLike.re_to_complex]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hlhs] at hre
  have hrhs1 : (Real.pi : ℂ) / -(-(b : ℂ)) = ((Real.pi / b : ℝ) : ℂ) := by push_cast; ring
  have hrhs2 : ((Real.pi / b : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / b) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
      ← Real.sqrt_eq_rpow]
  have hrhs3 : (0 : ℂ) - (Complex.I * u) ^ 2 / (4 * -(b : ℂ)) = ((-(u ^ 2 / (4 * b)) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  rw [hrhs1, hrhs2, hrhs3, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  exact hre

lemma integral_sin_sin_exp_neg_mul_sq (w ξ : ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, Real.sin (w * x) * Real.sin (ξ * x) * Real.exp (-b * x ^ 2) =
      (1 / 2 : ℝ) * Real.sqrt (Real.pi / b) *
        (Real.exp (-((w - ξ) ^ 2 / (4 * b))) - Real.exp (-((w + ξ) ^ 2 / (4 * b)))) := by
  have heq : (fun x : ℝ => Real.sin (w * x) * Real.sin (ξ * x) * Real.exp (-b * x ^ 2)) =
      (fun x : ℝ => (1 / 2 : ℝ) * (Real.cos ((w - ξ) * x) * Real.exp (-b * x ^ 2) -
        Real.cos ((w + ξ) * x) * Real.exp (-b * x ^ 2))) := by
    ext x
    have htrig : Real.sin (w * x) * Real.sin (ξ * x) =
        (Real.cos ((w - ξ) * x) - Real.cos ((w + ξ) * x)) / 2 := by
      rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
    rw [htrig]; ring
  have hint : ∀ u : ℝ, Integrable (fun x : ℝ => Real.cos (u * x) * Real.exp (-b * x ^ 2)) := by
    intro u
    refine (integrable_exp_neg_mul_sq hb).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |Real.cos (u * x)| * Real.exp (-b * x ^ 2) ≤ 1 * Real.exp (-b * x ^ 2) := by
          gcongr; exact Real.abs_cos_le_one _
      _ = Real.exp (-b * x ^ 2) := one_mul _
  rw [heq, integral_const_mul, integral_sub (hint _) (hint _),
    integral_cos_mul_exp_neg_mul_sq _ hb, integral_cos_mul_exp_neg_mul_sq _ hb]
  ring

lemma hermite_odd_integral_half (m : ℕ) :
    (-1 : ℝ) ^ m * ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) *
        Real.exp (-(1 / 2 : ℝ) * x ^ 2) * Real.tanh x =
      Real.sqrt (2 * Real.pi) *
        ∫ ξ in Ioi (0 : ℝ), ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) / Real.sinh (Real.pi * ξ / 2) := by
  have heq1 : (fun x : ℝ => Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) *
      Real.exp (-(1 / 2 : ℝ) * x ^ 2) * Real.tanh x) =
      (fun x : ℝ => ∫ ξ in Ioi (0 : ℝ), Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) *
        Real.exp (-(x ^ 2 / 2)) * (Real.sin (ξ * x) / Real.sinh (Real.pi * ξ / 2))) := by
    ext x
    rw [tanh_eq_integral_sin_div_sinh x, ← integral_const_mul]
    congr 1; ext ξ; ring_nf
  rw [heq1]
  let F : ℝ → ℝ → ℝ := fun x ξ =>
    Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) * Real.exp (-(x ^ 2 / 2)) *
      (Real.sin (ξ * x) / Real.sinh (Real.pi * ξ / 2))
  have hF_int : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hg : Integrable (fun x : ℝ => 4 * Real.exp (Real.pi / 4) *
        (|Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) * Real.exp (-(x ^ 2 / 2))| * (|x| + 1))) := by
      have h1 : Integrable (fun x : ℝ => |Polynomial.aeval x (Polynomial.hermite (2 * m + 1))| * |x| *
          Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
        have hpoly : ∃ C : ℝ, ∀ x : ℝ, |Polynomial.aeval x (Polynomial.hermite (2 * m + 1))| * |x| ≤
            C * (|x| + 1) ^ (2 * m + 2) := by
          let C : ℝ := ∑ k ∈ (Polynomial.hermite (2 * m + 1)).support,
            |((Polynomial.hermite (2 * m + 1)).coeff k : ℝ)|
          refine ⟨C, fun x => ?_⟩
          have hp : |Polynomial.aeval x (Polynomial.hermite (2 * m + 1))| ≤ C * (|x| + 1) ^ (2 * m + 1) := by
            simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
            calc |∑ k ∈ (Polynomial.hermite (2 * m + 1)).support,
                  ((Polynomial.hermite (2 * m + 1)).coeff k : ℝ) * x ^ k|
                ≤ ∑ k ∈ (Polynomial.hermite (2 * m + 1)).support,
                  |((Polynomial.hermite (2 * m + 1)).coeff k : ℝ) * x ^ k| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k ∈ (Polynomial.hermite (2 * m + 1)).support,
                  |((Polynomial.hermite (2 * m + 1)).coeff k : ℝ)| * (|x| + 1) ^ (2 * m + 1) := by
                  refine Finset.sum_le_sum fun k hk => ?_
                  rw [abs_mul, abs_pow]
                  have hk_le : k ≤ 2 * m + 1 := by
                    have hdeg := Polynomial.le_natDegree_of_mem_supp _ hk
                    rwa [Polynomial.natDegree_hermite] at hdeg
                  gcongr
                  exact (pow_le_pow_left₀ (abs_nonneg x) (by linarith) k).trans
                    (pow_le_pow_right₀ (by linarith [abs_nonneg x]) hk_le)
              _ = C * (|x| + 1) ^ (2 * m + 1) := (Finset.sum_mul _ _ _).symm
          have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
          calc |Polynomial.aeval x (Polynomial.hermite (2 * m + 1))| * |x|
              ≤ (C * (|x| + 1) ^ (2 * m + 1)) * (|x| + 1) :=
                mul_le_mul hp (by linarith) (abs_nonneg x) (by positivity)
            _ = C * (|x| + 1) ^ (2 * m + 2) := by rw [pow_succ]; ring
        obtain ⟨C, hC⟩ := hpoly
        have hint_pow : Integrable (fun x : ℝ => C * ((|x| + 1) ^ (2 * m + 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) := by
          have hexp : ∀ x : ℝ, (|x| + 1) ^ (2 * m + 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) =
              ∑ j ∈ Finset.range (2 * m + 3),
                ((Nat.choose (2 * m + 2) j : ℝ)) * (|x| ^ j * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
            intro x; rw [add_pow]; simp only [one_pow, mul_one]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_; ring
          simp_rw [hexp]
          exact (integrable_finset_sum _ fun j _ =>
            (integrable_abs_pow_mul_exp_neg_mul_sq j (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _).const_mul C
        refine hint_pow.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have := hC x
        calc |Polynomial.aeval x (Polynomial.hermite (2 * m + 1))| * |x| * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
            ≤ (C * (|x| + 1) ^ (2 * m + 2)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by gcongr
          _ = C * ((|x| + 1) ^ (2 * m + 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by ring
      have h2 := (integrable_hermite_mul_gaussian (2 * m + 1)).norm
      have heq_sum : ∀ x : ℝ, |Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) * Real.exp (-(x ^ 2 / 2))| * (|x| + 1) =
          |Polynomial.aeval x (Polynomial.hermite (2 * m + 1))| * |x| * Real.exp (-(1 / 2 : ℝ) * x ^ 2) +
            ‖Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) * Real.exp (-(x ^ 2 / 2))‖ := by
        intro x
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-(x ^ 2 / 2)) = Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by ring_nf
        rw [hexp]; ring
      simp_rw [heq_sum]
      exact (h1.add h2).const_mul _
    have hh : Integrable (fun ξ : ℝ => Real.exp (-(Real.pi / 4) * ξ)) (volume.restrict (Ioi (0 : ℝ))) :=
      integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0
    refine (hg.mul_prod hh).mono'
      ((by simp only [Function.uncurry, F]; fun_prop :
        Measurable (Function.uncurry F)).aestronglyMeasurable) ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂volume.prod (volume.restrict (Ioi (0 : ℝ))), p.2 ∈ Ioi (0 : ℝ) := by
      rw [Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioi)]
      exact Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi
    filter_upwards [hae] with p hp
    rcases p with ⟨x, ξ⟩
    have hξ : 0 < ξ := hp
    simp only [Function.uncurry_apply_pair, F, Real.norm_eq_abs]
    rw [abs_mul]
    calc |Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) * Real.exp (-(x ^ 2 / 2))| *
          |Real.sin (ξ * x) / Real.sinh (Real.pi * ξ / 2)|
        ≤ |Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) * Real.exp (-(x ^ 2 / 2))| *
            (4 * Real.exp (Real.pi / 4) * (|x| + 1) * Real.exp (-(Real.pi / 4) * ξ)) := by
          gcongr; exact abs_sin_div_sinh_le x ξ hξ
      _ = 4 * Real.exp (Real.pi / 4) *
            (|Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) * Real.exp (-(x ^ 2 / 2))| * (|x| + 1)) *
            Real.exp (-(Real.pi / 4) * ξ) := by ring
  rw [integral_integral_swap hF_int, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
  have hinner : ∫ x : ℝ, F x ξ =
      (∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) * Real.exp (-(x ^ 2 / 2)) * Real.sin (ξ * x)) /
        Real.sinh (Real.pi * ξ / 2) := by
    have : (fun x : ℝ => F x ξ) = (fun x : ℝ => (Real.sinh (Real.pi * ξ / 2))⁻¹ *
        (Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) * Real.exp (-(x ^ 2 / 2)) * Real.sin (ξ * x))) := by
      ext x; simp only [F]; ring
    rw [this, integral_const_mul]
    ring
  rw [hinner, integral_hermite_odd_mul_gaussian_sin]
  have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℝ) ^ m *
        (((-1 : ℝ) ^ m * Real.sqrt (2 * Real.pi) * ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2))) /
          Real.sinh (Real.pi * ξ / 2))
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (Real.sqrt (2 * Real.pi) *
          (ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) / Real.sinh (Real.pi * ξ / 2))) := by ring
    _ = Real.sqrt (2 * Real.pi) * (ξ ^ (2 * m + 1) * Real.exp (-(ξ ^ 2 / 2)) / Real.sinh (Real.pi * ξ / 2)) := by
        rw [hpow, one_mul]

lemma hermite_odd_integral_gt_half {a : ℝ} (ha : 1 / 2 < a) (m : ℕ) :
    (-1 : ℝ) ^ m * ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) *
        Real.exp (-a * x ^ 2) * Real.tanh x =
      (1 / Real.sqrt (2 * a - 1)) *
        ∫ w in Ioi (0 : ℝ), w ^ (2 * m + 1) * Real.exp (-(w ^ 2 / 2)) *
          ∫ ξ in Ioi (0 : ℝ),
            (Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
              Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1))))) / Real.sinh (Real.pi * ξ / 2) := by
  let b : ℝ := a - 1 / 2
  have hb : 0 < b := by dsimp [b]; linarith
  have h2b : 2 * a - 1 = 2 * b := by dsimp [b]; ring
  have h4b : 2 * (2 * a - 1) = 4 * b := by rw [h2b]; ring
  rw [h4b, h2b]
  have heq1 : (fun x : ℝ => Polynomial.aeval x (Polynomial.hermite (2 * m + 1)) *
      Real.exp (-a * x ^ 2) * Real.tanh x) =
      (fun x : ℝ => ∫ w in Ioi (0 : ℝ),
        (-1 : ℝ) ^ m * Real.sqrt (2 / Real.pi) * w ^ (2 * m + 1) * Real.exp (-(w ^ 2 / 2)) *
          Real.sin (w * x) * Real.exp (-b * x ^ 2) * Real.tanh x) := by
    ext x
    have h1 := hermite_odd_mul_gaussian_eq_sin_integral m x
    have hexp : Real.exp (-a * x ^ 2) = Real.exp (-(x ^ 2 / 2)) * Real.exp (-b * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; dsimp [b]; ring
    rw [hexp, ← mul_assoc, h1]
    have hpull : (∫ w in Ioi (0 : ℝ), (-1 : ℝ) ^ m * Real.sqrt (2 / Real.pi) *
        w ^ (2 * m + 1) * Real.exp (-(w ^ 2 / 2)) * Real.sin (w * x) * Real.exp (-b * x ^ 2) * Real.tanh x) =
        ((-1 : ℝ) ^ m * Real.sqrt (2 / Real.pi) * Real.exp (-b * x ^ 2) * Real.tanh x) *
          ∫ w in Ioi (0 : ℝ), w ^ (2 * m + 1) * Real.exp (-(w ^ 2 / 2)) * Real.sin (w * x) := by
      rw [← integral_const_mul]; congr 1; ext w; ring
    rw [hpull]
    ring
  rw [heq1]
  let F1 : ℝ → ℝ → ℝ := fun x w =>
    (-1 : ℝ) ^ m * Real.sqrt (2 / Real.pi) * w ^ (2 * m + 1) * Real.exp (-(w ^ 2 / 2)) *
      Real.sin (w * x) * Real.exp (-b * x ^ 2) * Real.tanh x
  have hF1_int : Integrable (Function.uncurry F1) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hg : Integrable (fun x : ℝ => Real.sqrt (2 / Real.pi) * Real.exp (-b * x ^ 2)) :=
      (integrable_exp_neg_mul_sq hb).const_mul _
    have hh : IntegrableOn (fun w : ℝ => w ^ (2 * m + 1) * Real.exp (-(w ^ 2 / 2))) (Ioi (0 : ℝ)) := by
      have hh' : IntegrableOn (fun w : ℝ => w ^ ((2 * m + 1 : ℕ) : ℝ) * Real.exp (-(1 / 2 : ℝ) * w ^ 2))
          (Ioi (0 : ℝ)) :=
        integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
          (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m + 1)])
      exact hh'.congr_fun (fun w _ => by dsimp; rw [Real.rpow_natCast]; ring_nf) measurableSet_Ioi
    refine (hg.mul_prod hh).mono'
      ((by simp only [Function.uncurry, F1, Real.tanh_eq_sinh_div_cosh]; fun_prop :
        Measurable (Function.uncurry F1)).aestronglyMeasurable) ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂volume.prod (volume.restrict (Ioi (0 : ℝ))), p.2 ∈ Ioi (0 : ℝ) := by
      rw [Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioi)]
      exact Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi
    filter_upwards [hae] with p hp
    rcases p with ⟨x, w⟩
    have hw : 0 < w := hp
    simp only [Function.uncurry_apply_pair, F1, Real.norm_eq_abs]
    have hpow : |(-1 : ℝ) ^ m| = 1 := by simp
    have hth : |Real.tanh x| ≤ 1 := by
      rw [abs_le]
      have hcosh : 0 < Real.cosh x := Real.cosh_pos x
      have hle : |Real.sinh x| ≤ Real.cosh x := by
        rw [Real.sinh_eq, Real.cosh_eq, abs_le]
        constructor <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]
      rw [Real.tanh_eq_sinh_div_cosh]
      constructor
      · rw [le_div_iff₀ hcosh]; linarith [neg_abs_le (Real.sinh x)]
      · rw [div_le_one hcosh]; exact le_trans (le_abs_self _) hle
    calc |(-1 : ℝ) ^ m * Real.sqrt (2 / Real.pi) * w ^ (2 * m + 1) * Real.exp (-(w ^ 2 / 2)) *
          Real.sin (w * x) * Real.exp (-b * x ^ 2) * Real.tanh x|
        = 1 * Real.sqrt (2 / Real.pi) * w ^ (2 * m + 1) * Real.exp (-(w ^ 2 / 2)) *
            |Real.sin (w * x)| * Real.exp (-b * x ^ 2) * |Real.tanh x| := by
          simp only [abs_mul, hpow, abs_of_nonneg (Real.sqrt_nonneg _),
            abs_pow, abs_of_pos hw, abs_of_pos (Real.exp_pos _)]
      _ ≤ 1 * Real.sqrt (2 / Real.pi) * w ^ (2 * m + 1) * Real.exp (-(w ^ 2 / 2)) *
            1 * Real.exp (-b * x ^ 2) * 1 := by
          gcongr; exact Real.abs_sin_le_one _
      _ = Real.sqrt (2 / Real.pi) * Real.exp (-b * x ^ 2) * (w ^ (2 * m + 1) * Real.exp (-(w ^ 2 / 2))) := by ring
  rw [integral_integral_swap hF1_int, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
  have hinner_w : ∫ x : ℝ, F1 x w =
      ((-1 : ℝ) ^ m * Real.sqrt (2 / Real.pi) * w ^ (2 * m + 1) * Real.exp (-(w ^ 2 / 2))) *
        ∫ x : ℝ, Real.sin (w * x) * Real.exp (-b * x ^ 2) * Real.tanh x := by
    rw [← integral_const_mul]; congr 1; ext x; simp only [F1]; ring
  rw [hinner_w]
  have hJ : ∫ x : ℝ, Real.sin (w * x) * Real.exp (-b * x ^ 2) * Real.tanh x =
      (1 / 2 : ℝ) * Real.sqrt (Real.pi / b) *
        ∫ ξ in Ioi (0 : ℝ),
          (Real.exp (-((w - ξ) ^ 2 / (4 * b))) - Real.exp (-((w + ξ) ^ 2 / (4 * b)))) /
            Real.sinh (Real.pi * ξ / 2) := by
    have heq2 : (fun x : ℝ => Real.sin (w * x) * Real.exp (-b * x ^ 2) * Real.tanh x) =
        (fun x : ℝ => ∫ ξ in Ioi (0 : ℝ),
          Real.sin (w * x) * Real.exp (-b * x ^ 2) * (Real.sin (ξ * x) / Real.sinh (Real.pi * ξ / 2))) := by
      ext x
      rw [tanh_eq_integral_sin_div_sinh x, ← integral_const_mul]
    rw [heq2]
    let F2 : ℝ → ℝ → ℝ := fun x ξ =>
      Real.sin (w * x) * Real.exp (-b * x ^ 2) * (Real.sin (ξ * x) / Real.sinh (Real.pi * ξ / 2))
    have hF2_int : Integrable (Function.uncurry F2) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hg : Integrable (fun x : ℝ => 4 * Real.exp (Real.pi / 4) * ((|x| + 1) * Real.exp (-b * x ^ 2))) := by
        have h1 : Integrable (fun x : ℝ => |x| * Real.exp (-b * x ^ 2)) := by
          simpa using integrable_abs_pow_mul_exp_neg_mul_sq 1 hb
        have h2 : Integrable (fun x : ℝ => Real.exp (-b * x ^ 2)) := integrable_exp_neg_mul_sq hb
        have heq_add : (fun x : ℝ => 4 * Real.exp (Real.pi / 4) * ((|x| + 1) * Real.exp (-b * x ^ 2))) =
            (fun x : ℝ => 4 * Real.exp (Real.pi / 4) * (|x| * Real.exp (-b * x ^ 2) + Real.exp (-b * x ^ 2))) := by
          ext x; ring
        rw [heq_add]
        exact (h1.add h2).const_mul _
      have hh : Integrable (fun ξ : ℝ => Real.exp (-(Real.pi / 4) * ξ)) (volume.restrict (Ioi (0 : ℝ))) :=
        integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0
      refine (hg.mul_prod hh).mono'
        ((by simp only [Function.uncurry, F2]; fun_prop :
          Measurable (Function.uncurry F2)).aestronglyMeasurable) ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂volume.prod (volume.restrict (Ioi (0 : ℝ))), p.2 ∈ Ioi (0 : ℝ) := by
        rw [Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioi)]
        exact Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi
      filter_upwards [hae] with p hp
      rcases p with ⟨x, ξ⟩
      have hξ : 0 < ξ := hp
      simp only [Function.uncurry_apply_pair, F2, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      calc |Real.sin (w * x)| * Real.exp (-b * x ^ 2) * |Real.sin (ξ * x) / Real.sinh (Real.pi * ξ / 2)|
          ≤ 1 * Real.exp (-b * x ^ 2) *
              (4 * Real.exp (Real.pi / 4) * (|x| + 1) * Real.exp (-(Real.pi / 4) * ξ)) := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact abs_sin_div_sinh_le x ξ hξ
        _ = 4 * Real.exp (Real.pi / 4) * ((|x| + 1) * Real.exp (-b * x ^ 2)) * Real.exp (-(Real.pi / 4) * ξ) := by ring
    rw [integral_integral_swap hF2_int, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
    have hinner_ξ : ∫ x : ℝ, F2 x ξ =
        (∫ x : ℝ, Real.sin (w * x) * Real.sin (ξ * x) * Real.exp (-b * x ^ 2)) /
          Real.sinh (Real.pi * ξ / 2) := by
      have : (fun x : ℝ => F2 x ξ) = (fun x : ℝ => (Real.sinh (Real.pi * ξ / 2))⁻¹ *
          (Real.sin (w * x) * Real.sin (ξ * x) * Real.exp (-b * x ^ 2))) := by
        ext x; simp only [F2]; ring
      rw [this, integral_const_mul]
      ring
    rw [hinner_ξ, integral_sin_sin_exp_neg_mul_sq w ξ hb]
    ring
  rw [hJ]
  have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsqrt : Real.sqrt (2 / Real.pi) * ((1 / 2 : ℝ) * Real.sqrt (Real.pi / b)) = 1 / Real.sqrt (2 * b) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by positivity)]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [Real.sqrt_mul (by norm_num)]
    field_simp
    linarith [h2]
  calc (-1 : ℝ) ^ m *
        ((-1 : ℝ) ^ m * Real.sqrt (2 / Real.pi) * w ^ (2 * m + 1) * Real.exp (-(w ^ 2 / 2)) *
          ((1 / 2 : ℝ) * Real.sqrt (Real.pi / b) *
            ∫ ξ in Ioi (0 : ℝ),
              (Real.exp (-((w - ξ) ^ 2 / (4 * b))) - Real.exp (-((w + ξ) ^ 2 / (4 * b)))) /
                Real.sinh (Real.pi * ξ / 2)))
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
          (Real.sqrt (2 / Real.pi) * ((1 / 2 : ℝ) * Real.sqrt (Real.pi / b))) *
          (w ^ (2 * m + 1) * Real.exp (-(w ^ 2 / 2)) *
            ∫ ξ in Ioi (0 : ℝ),
              (Real.exp (-((w - ξ) ^ 2 / (4 * b))) - Real.exp (-((w + ξ) ^ 2 / (4 * b)))) /
                Real.sinh (Real.pi * ξ / 2)) := by ring
    _ = (1 / Real.sqrt (2 * b)) *
          (w ^ (2 * m + 1) * Real.exp (-(w ^ 2 / 2)) *
            ∫ ξ in Ioi (0 : ℝ),
              (Real.exp (-((w - ξ) ^ 2 / (4 * b))) - Real.exp (-((w + ξ) ^ 2 / (4 * b)))) /
                Real.sinh (Real.pi * ξ / 2)) := by rw [hpow, one_mul, hsqrt]

/-! ### Section 5: Uniform lower bound and main theorem -/

lemma integral_lower_bound_core (n : ℕ) (hn : 1 ≤ n) :
    2 * Real.exp (-1 - Real.pi / 2) * Real.exp (-(2 + Real.pi / 2) * Real.sqrt n) *
        Real.sqrt (n.factorial : ℝ) ≤
      ∫ w in Icc (Real.sqrt n) (Real.sqrt n + 1),
        w ^ n * Real.exp (-(w ^ 2 / 2)) * (2 * Real.exp (-(Real.pi / 2) * w)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hconst_le : ∀ w ∈ Icc (Real.sqrt n) (Real.sqrt n + 1),
      (Real.sqrt n) ^ n * Real.exp (-((Real.sqrt n + 1) ^ 2 / 2)) *
          (2 * Real.exp (-(Real.pi / 2) * (Real.sqrt n + 1))) ≤
        w ^ n * Real.exp (-(w ^ 2 / 2)) * (2 * Real.exp (-(Real.pi / 2) * w)) := by
    intro w hw
    have hw_nonneg : 0 ≤ w := le_trans hsqrt_pos.le hw.1
    have hw1 : (Real.sqrt n) ^ n ≤ w ^ n := pow_le_pow_left₀ hsqrt_pos.le hw.1 n
    have hw2 : Real.exp (-((Real.sqrt n + 1) ^ 2 / 2)) ≤ Real.exp (-(w ^ 2 / 2)) := by
      rw [Real.exp_le_exp]
      have : w ^ 2 ≤ (Real.sqrt n + 1) ^ 2 := pow_le_pow_left₀ hw_nonneg hw.2 2
      linarith
    have hw3 : 2 * Real.exp (-(Real.pi / 2) * (Real.sqrt n + 1)) ≤ 2 * Real.exp (-(Real.pi / 2) * w) := by
      rw [mul_le_mul_iff_right₀ two_pos, Real.exp_le_exp]
      nlinarith [Real.pi_pos, hw.2]
    gcongr
  have hint_rhs : IntegrableOn
      (fun w : ℝ => w ^ n * Real.exp (-(w ^ 2 / 2)) * (2 * Real.exp (-(Real.pi / 2) * w)))
      (Icc (Real.sqrt n) (Real.sqrt n + 1)) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint_rhs
    measurableSet_Icc hconst_le
  rw [setIntegral_const, smul_eq_mul] at hmono
  have hvol : volume.real (Icc (Real.sqrt n) (Real.sqrt n + 1)) = 1 := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hvol, one_mul] at hmono
  have hfac := factorial_upper_bound n hn
  have hfac_sqrt : Real.sqrt (n.factorial : ℝ) ≤
      Real.exp (1 / 2) * Real.exp (Real.sqrt n) * (Real.sqrt n) ^ n * Real.exp (-(n : ℝ) / 2) := by
    have hsq : Real.sqrt (Real.exp 1 * n * ((n : ℝ) / Real.exp 1) ^ n) =
        Real.sqrt (Real.exp 1) * Real.sqrt n * (Real.sqrt n) ^ n * Real.exp (-(n : ℝ) / 2) := by
      have h2 : Real.sqrt (((n : ℝ) / Real.exp 1) ^ n) = (Real.sqrt n) ^ n * Real.exp (-(n : ℝ) / 2) := by
        rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hn_pos.le,
          ← Real.exp_nat_mul, Nat.cast_ofNat, div_pow, ← Real.exp_nat_mul]
        have hmul : (2 : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) := by ring
        rw [hmul, mul_one, Real.exp_neg, div_eq_mul_inv]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), h2]
      ring
    have hsqrt_le : Real.sqrt n ≤ Real.exp (Real.sqrt n) := by
      linarith [Real.add_one_lt_exp (hsqrt_pos.ne')]
    have he1 : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 1; norm_num
    calc Real.sqrt (n.factorial : ℝ)
        ≤ Real.sqrt (Real.exp 1 * n * ((n : ℝ) / Real.exp 1) ^ n) := Real.sqrt_le_sqrt hfac
      _ = Real.sqrt (Real.exp 1) * Real.sqrt n * (Real.sqrt n) ^ n * Real.exp (-(n : ℝ) / 2) := hsq
      _ ≤ Real.exp (1 / 2) * Real.exp (Real.sqrt n) * (Real.sqrt n) ^ n * Real.exp (-(n : ℝ) / 2) := by
          rw [he1]; gcongr
  have hexp_eq : Real.exp (-((Real.sqrt n + 1) ^ 2 / 2)) * (2 * Real.exp (-(Real.pi / 2) * (Real.sqrt n + 1))) =
      2 * Real.exp (-1 - Real.pi / 2) * Real.exp (-(2 + Real.pi / 2) * Real.sqrt n) *
        (Real.exp (1 / 2) * Real.exp (Real.sqrt n) * Real.exp (-(n : ℝ) / 2)) := by
    have hsq_n : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
    rw [show (Real.sqrt n + 1) ^ 2 / 2 = (n : ℝ) / 2 + Real.sqrt n + 1 / 2 by
      linear_combination hsq_n / 2]
    have h1 : Real.exp (-((n : ℝ) / 2 + Real.sqrt n + 1 / 2)) * (2 * Real.exp (-(Real.pi / 2) * (Real.sqrt n + 1))) =
        2 * Real.exp (-((n : ℝ) / 2 + Real.sqrt n + 1 / 2) + (-(Real.pi / 2) * (Real.sqrt n + 1))) := by
      rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Real.exp_add]
    rw [h1]
    have h2 : 2 * Real.exp (-1 - Real.pi / 2) * Real.exp (-(2 + Real.pi / 2) * Real.sqrt n) *
        (Real.exp (1 / 2) * Real.exp (Real.sqrt n) * Real.exp (-(n : ℝ) / 2)) =
        2 * Real.exp ((-1 - Real.pi / 2) + -(2 + Real.pi / 2) * Real.sqrt n + (1 / 2 + Real.sqrt n + -(n : ℝ) / 2)) := by
      simp only [mul_assoc, ← Real.exp_add]
    rw [h2]
    congr 2; ring
  calc 2 * Real.exp (-1 - Real.pi / 2) * Real.exp (-(2 + Real.pi / 2) * Real.sqrt n) *
        Real.sqrt (n.factorial : ℝ)
      ≤ 2 * Real.exp (-1 - Real.pi / 2) * Real.exp (-(2 + Real.pi / 2) * Real.sqrt n) *
          (Real.exp (1 / 2) * Real.exp (Real.sqrt n) * (Real.sqrt n) ^ n * Real.exp (-(n : ℝ) / 2)) := by
        gcongr
    _ = (Real.sqrt n) ^ n * (2 * Real.exp (-1 - Real.pi / 2) * Real.exp (-(2 + Real.pi / 2) * Real.sqrt n) *
          (Real.exp (1 / 2) * Real.exp (Real.sqrt n) * Real.exp (-(n : ℝ) / 2))) := by ring
    _ = (Real.sqrt n) ^ n * (Real.exp (-((Real.sqrt n + 1) ^ 2 / 2)) *
          (2 * Real.exp (-(Real.pi / 2) * (Real.sqrt n + 1)))) := by rw [← hexp_eq]
    _ = (Real.sqrt n) ^ n * Real.exp (-((Real.sqrt n + 1) ^ 2 / 2)) *
          (2 * Real.exp (-(Real.pi / 2) * (Real.sqrt n + 1))) := by ring
    _ ≤ ∫ w in Icc (Real.sqrt n) (Real.sqrt n + 1),
          w ^ n * Real.exp (-(w ^ 2 / 2)) * (2 * Real.exp (-(Real.pi / 2) * w)) := hmono

lemma bound_half (m : ℕ) :
    2 * Real.exp (-1 - Real.pi / 2) * Real.exp (-(2 + Real.pi / 2) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ≤
      |coefficient (1 / 2) (2 * m + 1)| := by
  set n : ℕ := 2 * m + 1
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_n : 1 ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hrep := hermite_odd_integral_half m
  have hnonneg : ∀ ξ ∈ Ioi (0 : ℝ),
      0 ≤ ξ ^ n * Real.exp (-(ξ ^ 2 / 2)) / Real.sinh (Real.pi * ξ / 2) := by
    intro ξ hξ
    have hξ_pos : 0 < ξ := hξ
    have hsinh : 0 < Real.sinh (Real.pi * ξ / 2) := sinh_pos_of_pos (by positivity)
    positivity
  have hint_Ioi : IntegrableOn (fun ξ : ℝ => ξ ^ n * Real.exp (-(ξ ^ 2 / 2)) / Real.sinh (Real.pi * ξ / 2))
      (Ioi 0) := by
    have hbound : IntegrableOn (fun ξ : ℝ => (1 + 2 * ξ ^ n) * Real.exp (-(1 / 2 : ℝ) * ξ ^ 2)) (Ioi 0) := by
      have h1 : IntegrableOn (fun ξ : ℝ => Real.exp (-(1 / 2 : ℝ) * ξ ^ 2)) (Ioi 0) :=
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
      have h2 : IntegrableOn (fun ξ : ℝ => 2 * (ξ ^ n * Real.exp (-(1 / 2 : ℝ) * ξ ^ 2))) (Ioi 0) := by
        have h2' : IntegrableOn (fun ξ : ℝ => 2 * (ξ ^ (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * ξ ^ 2))) (Ioi 0) :=
          (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
            (by linarith [Nat.cast_nonneg (α := ℝ) n])).const_mul 2
        exact h2'.congr_fun (fun ξ _ => by dsimp; rw [Real.rpow_natCast]) measurableSet_Ioi
      refine (h1.add h2).congr_fun (fun ξ _ => by dsimp; ring) measurableSet_Ioi
    refine hbound.mono' ((by fun_prop : Measurable _).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ => ?_)
    have hξ_pos : 0 < ξ := hξ
    have hsinh_pos : 0 < Real.sinh (Real.pi * ξ / 2) := sinh_pos_of_pos (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg ξ hξ)]
    have hexp_eq : Real.exp (-(ξ ^ 2 / 2)) = Real.exp (-(1 / 2 : ℝ) * ξ ^ 2) := by ring_nf
    rcases le_or_gt ξ 1 with hξ1 | hξ1
    · have h1 : Real.pi * ξ / 2 ≤ Real.sinh (Real.pi * ξ / 2) := self_le_sinh (by positivity)
      have hpow_le : ξ ^ (2 * m) ≤ 1 := pow_le_one₀ hξ_pos.le hξ1
      have hdiv : ξ ^ n / Real.sinh (Real.pi * ξ / 2) ≤ 1 := by
        calc ξ ^ n / Real.sinh (Real.pi * ξ / 2)
            ≤ ξ ^ n / (Real.pi * ξ / 2) := by gcongr
          _ = (2 / Real.pi) * ξ ^ (2 * m) := by
              have hξne := hξ_pos.ne'
              simp only [n, pow_succ]
              field_simp
          _ ≤ 1 * 1 := by
              gcongr
              rw [div_le_one Real.pi_pos]
              exact Real.two_le_pi
          _ = 1 := one_mul 1
      calc ξ ^ n * Real.exp (-(ξ ^ 2 / 2)) / Real.sinh (Real.pi * ξ / 2)
          = (ξ ^ n / Real.sinh (Real.pi * ξ / 2)) * Real.exp (-(1 / 2 : ℝ) * ξ ^ 2) := by
            rw [hexp_eq]; ring
        _ ≤ (1 + 2 * ξ ^ n) * Real.exp (-(1 / 2 : ℝ) * ξ ^ 2) := by
            have : 1 ≤ 1 + 2 * ξ ^ n := by linarith [pow_nonneg hξ.out.le n]
            gcongr
            exact le_trans hdiv this
    · have hexp_ge : 2 ≤ Real.exp (Real.pi * ξ / 2) := by
        have hpi2 : 1 ≤ Real.pi * ξ / 2 := by nlinarith [Real.two_le_pi]
        linarith [Real.add_one_lt_exp (by linarith : Real.pi * ξ / 2 ≠ 0)]
      have hsinh_ge : 1 / 2 ≤ Real.sinh (Real.pi * ξ / 2) := by
        rw [Real.sinh_eq]
        have hneg : Real.exp (-(Real.pi * ξ / 2)) ≤ 1 / 2 := by
          rw [Real.exp_neg]
          have := inv_anti₀ two_pos hexp_ge
          linarith
        linarith
      calc ξ ^ n * Real.exp (-(ξ ^ 2 / 2)) / Real.sinh (Real.pi * ξ / 2)
          ≤ ξ ^ n * Real.exp (-(1 / 2 : ℝ) * ξ ^ 2) / (1 / 2) := by
            rw [hexp_eq]; gcongr
        _ = (2 * ξ ^ n) * Real.exp (-(1 / 2 : ℝ) * ξ ^ 2) := by ring
        _ ≤ (1 + 2 * ξ ^ n) * Real.exp (-(1 / 2 : ℝ) * ξ ^ 2) := by gcongr; linarith
  have hsub : Icc (Real.sqrt n) (Real.sqrt n + 1) ⊆ Ioi (0 : ℝ) := fun ξ hξ => by
    simp only [mem_Icc] at hξ
    simp only [mem_Ioi]
    linarith
  have hint_sub : IntegrableOn (fun ξ : ℝ => ξ ^ n * Real.exp (-(ξ ^ 2 / 2)) / Real.sinh (Real.pi * ξ / 2))
      (Icc (Real.sqrt n) (Real.sqrt n + 1)) := hint_Ioi.mono_set hsub
  have hset_mono : ∫ ξ in Icc (Real.sqrt n) (Real.sqrt n + 1),
        ξ ^ n * Real.exp (-(ξ ^ 2 / 2)) / Real.sinh (Real.pi * ξ / 2) ≤
      ∫ ξ in Ioi (0 : ℝ), ξ ^ n * Real.exp (-(ξ ^ 2 / 2)) / Real.sinh (Real.pi * ξ / 2) :=
    setIntegral_mono_set hint_Ioi (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg) hsub.eventuallyLE
  have hpt_mono : ∫ w in Icc (Real.sqrt n) (Real.sqrt n + 1),
        w ^ n * Real.exp (-(w ^ 2 / 2)) * (2 * Real.exp (-(Real.pi / 2) * w)) ≤
      ∫ ξ in Icc (Real.sqrt n) (Real.sqrt n + 1),
        ξ ^ n * Real.exp (-(ξ ^ 2 / 2)) / Real.sinh (Real.pi * ξ / 2) := by
    refine setIntegral_mono_on (Continuous.continuousOn (by fun_prop)).integrableOn_Icc hint_sub
      measurableSet_Icc fun ξ hξ => ?_
    have hξ_pos : 0 < ξ := hsub hξ
    have hsinh_pos : 0 < Real.sinh (Real.pi * ξ / 2) := sinh_pos_of_pos (by positivity)
    have hsinh_ub : Real.sinh (Real.pi * ξ / 2) ≤ Real.exp (Real.pi * ξ / 2) / 2 :=
      sinh_le_half_exp (by positivity)
    calc ξ ^ n * Real.exp (-(ξ ^ 2 / 2)) * (2 * Real.exp (-(Real.pi / 2) * ξ))
        = ξ ^ n * Real.exp (-(ξ ^ 2 / 2)) / (Real.exp (Real.pi * ξ / 2) / 2) := by
          rw [show -(Real.pi / 2) * ξ = -(Real.pi * ξ / 2) by ring, Real.exp_neg]
          field_simp
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ ξ ^ n * Real.exp (-(ξ ^ 2 / 2)) / Real.sinh (Real.pi * ξ / 2) := by gcongr
  have hcore := integral_lower_bound_core n hn
  have hintegral_lb : 2 * Real.exp (-1 - Real.pi / 2) * Real.exp (-(2 + Real.pi / 2) * Real.sqrt n) *
        Real.sqrt (n.factorial : ℝ) ≤
      ∫ ξ in Ioi (0 : ℝ), ξ ^ n * Real.exp (-(ξ ^ 2 / 2)) / Real.sinh (Real.pi * ξ / 2) :=
    le_trans hcore (le_trans hpt_mono hset_mono)
  have hcoeff_abs : |coefficient (1 / 2) n| =
      (∫ ξ in Ioi (0 : ℝ), ξ ^ n * Real.exp (-(ξ ^ 2 / 2)) / Real.sinh (Real.pi * ξ / 2)) /
        Real.sqrt (n.factorial : ℝ) := by
    unfold coefficient
    have hI_eq : |∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite n) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) * Real.tanh x| =
        Real.sqrt (2 * Real.pi) *
          ∫ ξ in Ioi (0 : ℝ), ξ ^ n * Real.exp (-(ξ ^ 2 / 2)) / Real.sinh (Real.pi * ξ / 2) := by
      have h1 : |(-1 : ℝ) ^ m * ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite n) *
          Real.exp (-(1 / 2 : ℝ) * x ^ 2) * Real.tanh x| =
          |∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite n) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) * Real.tanh x| := by
        rw [abs_mul]; simp
      rw [← h1, hrep, abs_of_nonneg]
      exact mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi hnonneg)
    rw [abs_div, abs_of_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))),
      hI_eq]
    have hsqrt2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  rw [hcoeff_abs]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  exact hintegral_lb

lemma bound_gt_half {a : ℝ} (ha : 1 / 2 < a) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ m : ℕ, c * Real.exp (-d * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ≤
        |coefficient a (2 * m + 1)| := by
  let b : ℝ := a - 1 / 2
  have hb : 0 < b := by dsimp [b]; linarith
  let σ : ℝ := Real.sqrt (2 * b)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : σ ^ 2 = 2 * b := Real.sq_sqrt (by positivity)
  have h2a : 2 * a - 1 = 2 * b := by dsimp [b]; ring
  have h1_exp : 0 < 1 - Real.exp (-1 / b) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hb
  let c : ℝ := 2 * Real.exp (-1 / 2) * (1 - Real.exp (-1 / b)) *
      Real.exp (-(Real.pi / 2) * σ) * Real.exp (-1 - Real.pi / 2) / Real.sqrt (2 * Real.pi)
  let d : ℝ := 2 + Real.pi / 2
  refine ⟨c, d, by positivity, by positivity, fun m => ?_⟩
  set n : ℕ := 2 * m + 1
  have hn : 1 ≤ n := by omega
  have hrep := hermite_odd_integral_gt_half ha m
  let inner : ℝ → ℝ := fun w => ∫ ξ in Ioi (0 : ℝ),
    (Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
      Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1))))) / Real.sinh (Real.pi * ξ / 2)
  have hinner_nonneg_pt : ∀ w ξ : ℝ, 0 < w → 0 < ξ →
      0 ≤ (Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
        Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1))))) / Real.sinh (Real.pi * ξ / 2) := by
    intro w ξ hw hξ
    have hsinh : 0 < Real.sinh (Real.pi * ξ / 2) := sinh_pos_of_pos (by positivity)
    have hle : (w - ξ) ^ 2 ≤ (w + ξ) ^ 2 := by nlinarith
    have hexp_le : Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1)))) ≤
        Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) := by
      rw [Real.exp_le_exp]
      gcongr
      linarith
    exact div_nonneg (sub_nonneg.mpr hexp_le) hsinh.le
  have hinner_nonneg : ∀ w ∈ Ioi (0 : ℝ), 0 ≤ inner w := fun w hw =>
    setIntegral_nonneg measurableSet_Ioi fun ξ hξ => hinner_nonneg_pt w ξ hw hξ
  have hinner_pt_le : ∀ w ξ : ℝ, 0 < w → 0 < ξ →
      (Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
        Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1))))) / Real.sinh (Real.pi * ξ / 2) ≤
      (2 * w / (Real.pi * b) + 4) * Real.exp (Real.pi / 4) * Real.exp (-(Real.pi / 4) * ξ) := by
    intro w ξ hw hξ_pos
    have h4b : 2 * (2 * a - 1) = 4 * b := by rw [h2a]; ring
    have hsinh_pos : 0 < Real.sinh (Real.pi * ξ / 2) := sinh_pos_of_pos (by positivity)
    have hdiff_le : Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
        Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1)))) ≤ min 1 (w * ξ / b) := by
      rw [h4b]
      have hle1 : Real.exp (-((w - ξ) ^ 2 / (4 * b))) - Real.exp (-((w + ξ) ^ 2 / (4 * b))) ≤ 1 := by
        have h1 : Real.exp (-((w - ξ) ^ 2 / (4 * b))) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_nonpos]; positivity
        linarith [Real.exp_pos (-((w + ξ) ^ 2 / (4 * b)))]
      have hle2 : Real.exp (-((w - ξ) ^ 2 / (4 * b))) - Real.exp (-((w + ξ) ^ 2 / (4 * b))) ≤ w * ξ / b := by
        have hdiff_exp : (w + ξ) ^ 2 / (4 * b) - (w - ξ) ^ 2 / (4 * b) = w * ξ / b := by field_simp; ring
        have hfact : Real.exp (-((w - ξ) ^ 2 / (4 * b))) - Real.exp (-((w + ξ) ^ 2 / (4 * b))) =
            Real.exp (-((w - ξ) ^ 2 / (4 * b))) * (1 - Real.exp (-(w * ξ / b))) := by
          rw [show Real.exp (-((w - ξ) ^ 2 / (4 * b))) * (1 - Real.exp (-(w * ξ / b))) =
            Real.exp (-((w - ξ) ^ 2 / (4 * b))) -
              Real.exp (-((w - ξ) ^ 2 / (4 * b))) * Real.exp (-(w * ξ / b)) by ring, ← Real.exp_add]
          congr 2; rw [← hdiff_exp]; ring
        have h1m : 1 - Real.exp (-(w * ξ / b)) ≤ w * ξ / b := by
          have hne : -(w * ξ / b) ≠ 0 := neg_ne_zero.mpr (div_pos (mul_pos hw hξ_pos) hb).ne'
          linarith [Real.add_one_lt_exp hne]
        have hle1' : Real.exp (-((w - ξ) ^ 2 / (4 * b))) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_nonpos]; positivity
        have hsub_nn : 0 ≤ 1 - Real.exp (-(w * ξ / b)) := by
          rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]; positivity
        rw [hfact]
        calc Real.exp (-((w - ξ) ^ 2 / (4 * b))) * (1 - Real.exp (-(w * ξ / b)))
            ≤ 1 * (w * ξ / b) := mul_le_mul hle1' h1m hsub_nn zero_le_one
          _ = w * ξ / b := one_mul _
      exact le_min hle1 hle2
    rcases le_or_gt ξ 1 with hξ1 | hξ1
    · have h1 : Real.pi * ξ / 2 ≤ Real.sinh (Real.pi * ξ / 2) := self_le_sinh (by positivity)
      have h2 : (Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
          Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1))))) / Real.sinh (Real.pi * ξ / 2) ≤
          2 * w / (Real.pi * b) := by
        calc (Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
              Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1))))) / Real.sinh (Real.pi * ξ / 2)
            ≤ (w * ξ / b) / (Real.pi * ξ / 2) := by
              gcongr
              · exact hdiff_le.trans (min_le_right _ _)
          _ = 2 * w / (Real.pi * b) := by have hξne := hξ_pos.ne'; field_simp
      have hexp1 : 1 ≤ Real.exp (Real.pi / 4) * Real.exp (-(Real.pi / 4) * ξ) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith [Real.pi_pos]
      have hpos2 : 0 ≤ 2 * w / (Real.pi * b) := by positivity
      calc (Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
            Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1))))) / Real.sinh (Real.pi * ξ / 2)
          ≤ 2 * w / (Real.pi * b) := h2
        _ ≤ (2 * w / (Real.pi * b)) * (Real.exp (Real.pi / 4) * Real.exp (-(Real.pi / 4) * ξ)) := by
            nth_rw 1 [← mul_one (2 * w / (Real.pi * b))]
            exact mul_le_mul_of_nonneg_left hexp1 hpos2
        _ ≤ (2 * w / (Real.pi * b) + 4) * Real.exp (Real.pi / 4) * Real.exp (-(Real.pi / 4) * ξ) := by
            have hexp_pos : 0 ≤ Real.exp (Real.pi / 4) * Real.exp (-(Real.pi / 4) * ξ) := by positivity
            nlinarith
    · have hexp_ge : 2 ≤ Real.exp (Real.pi * ξ / 2) := by
        have hpi2 : 1 ≤ Real.pi * ξ / 2 := by nlinarith [Real.two_le_pi]
        linarith [Real.add_one_lt_exp (by linarith : Real.pi * ξ / 2 ≠ 0)]
      have hsinh_ge : Real.exp (Real.pi * ξ / 2) / 4 ≤ Real.sinh (Real.pi * ξ / 2) := by
        rw [Real.sinh_eq]
        have hneg : Real.exp (-(Real.pi * ξ / 2)) ≤ Real.exp (Real.pi * ξ / 2) / 2 := by
          rw [Real.exp_neg]; have := inv_anti₀ two_pos hexp_ge; linarith
        linarith
      have hdiv : (Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
          Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1))))) / Real.sinh (Real.pi * ξ / 2) ≤
          4 * Real.exp (-(Real.pi / 2) * ξ) := by
        calc (Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
              Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1))))) / Real.sinh (Real.pi * ξ / 2)
            ≤ 1 / (Real.exp (Real.pi * ξ / 2) / 4) := by
              gcongr
              · exact hdiff_le.trans (min_le_left _ _)
          _ = 4 * Real.exp (-(Real.pi / 2) * ξ) := by
              rw [one_div_div, show -(Real.pi / 2) * ξ = -(Real.pi * ξ / 2) by ring, Real.exp_neg]
              ring
      have hexp_le : Real.exp (-(Real.pi / 2) * ξ) ≤ Real.exp (-(Real.pi / 4) * ξ) := by
        rw [Real.exp_le_exp]; nlinarith [Real.pi_pos]
      have hge1 : 1 ≤ Real.exp (Real.pi / 4) := by rw [Real.one_le_exp_iff]; positivity
      have hpos2 : 0 ≤ 2 * w / (Real.pi * b) := by positivity
      calc (Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
            Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1))))) / Real.sinh (Real.pi * ξ / 2)
          ≤ 4 * Real.exp (-(Real.pi / 2) * ξ) := hdiv
        _ ≤ 4 * Real.exp (-(Real.pi / 4) * ξ) := by gcongr
        _ ≤ (2 * w / (Real.pi * b) + 4) * Real.exp (Real.pi / 4) * Real.exp (-(Real.pi / 4) * ξ) := by
            have h4_le : 4 ≤ (2 * w / (Real.pi * b) + 4) * Real.exp (Real.pi / 4) := by
              calc (4 : ℝ) = 4 * 1 := (mul_one 4).symm
                _ ≤ (2 * w / (Real.pi * b) + 4) * Real.exp (Real.pi / 4) :=
                    mul_le_mul (by linarith) hge1 zero_le_one (by positivity)
            exact mul_le_mul_of_nonneg_right h4_le (Real.exp_pos _).le
  have hinner_int : ∀ w : ℝ, 0 < w → IntegrableOn (fun ξ : ℝ =>
      (Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
        Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1))))) / Real.sinh (Real.pi * ξ / 2)) (Ioi 0) := by
    intro w hw
    have hbound : IntegrableOn (fun ξ : ℝ => (2 * w / (Real.pi * b) + 4) * Real.exp (Real.pi / 4) *
        Real.exp (-(Real.pi / 4) * ξ)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0).const_mul _
    refine hbound.mono' ((by fun_prop : Measurable _).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ => ?_)
    have hξ_pos : 0 < ξ := hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (hinner_nonneg_pt w ξ hw hξ_pos)]
    exact hinner_pt_le w ξ hw hξ_pos
  have hinner_lb : ∀ w : ℝ, 1 ≤ w →
      2 * Real.exp (-1 / 2) * (1 - Real.exp (-1 / b)) * Real.exp (-(Real.pi / 2) * σ) *
          Real.exp (-(Real.pi / 2) * w) * σ ≤ inner w := by
    intro w hw
    have hw_pos : 0 < w := by linarith
    have hsub : Icc w (w + σ) ⊆ Ioi (0 : ℝ) := fun ξ hξ => by
      simp only [mem_Icc] at hξ
      simp only [mem_Ioi]
      linarith
    have hint_sub := (hinner_int w hw_pos).mono_set hsub
    have hset_mono := setIntegral_mono_set (hinner_int w hw_pos)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ => hinner_nonneg_pt w ξ hw_pos hξ)
      hsub.eventuallyLE
    have hconst_le : ∀ ξ ∈ Icc w (w + σ),
        2 * Real.exp (-1 / 2) * (1 - Real.exp (-1 / b)) * Real.exp (-(Real.pi / 2) * σ) *
            Real.exp (-(Real.pi / 2) * w) ≤
          (Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
            Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1))))) / Real.sinh (Real.pi * ξ / 2) := by
      intro ξ hξ
      have hξ_ge1 : 1 ≤ ξ := le_trans hw hξ.1
      have hsinh_pos : 0 < Real.sinh (Real.pi * ξ / 2) := sinh_pos_of_pos (by positivity)
      have hsinh_ub : Real.sinh (Real.pi * ξ / 2) ≤ Real.exp (Real.pi * ξ / 2) / 2 :=
        sinh_le_half_exp (by positivity)
      have h4b : 2 * (2 * a - 1) = 4 * b := by rw [h2a]; ring
      have hsq_le : (w - ξ) ^ 2 / (2 * (2 * a - 1)) ≤ 1 / 2 := by
        rw [h4b]
        have h1 : (w - ξ) ^ 2 ≤ σ ^ 2 := by
          have : |w - ξ| ≤ σ := by
            rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
          nlinarith [abs_nonneg (w - ξ), sq_abs (w - ξ)]
        rw [hσ2] at h1
        rw [div_le_div_iff₀ (by positivity) two_pos]
        linarith
      have hexp1 : Real.exp (-1 / 2) ≤ Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) := by
        rw [Real.exp_le_exp]; linarith
      have hdiff_exp : (w + ξ) ^ 2 / (2 * (2 * a - 1)) - (w - ξ) ^ 2 / (2 * (2 * a - 1)) = w * ξ / b := by
        rw [h4b]; field_simp; ring
      have hfact : Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
          Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1)))) =
          Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) * (1 - Real.exp (-(w * ξ / b))) := by
        rw [show Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) * (1 - Real.exp (-(w * ξ / b))) =
          Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
            Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) * Real.exp (-(w * ξ / b)) by ring, ← Real.exp_add]
        congr 2; rw [← hdiff_exp]; ring
      have h1_le : 1 - Real.exp (-1 / b) ≤ 1 - Real.exp (-(w * ξ / b)) := by
        have hwx : 1 ≤ w * ξ := one_le_mul_of_one_le_of_one_le hw hξ_ge1
        have : -(w * ξ / b) ≤ -1 / b := by
          rw [neg_div, neg_le_neg_iff, div_le_div_iff_of_pos_right hb]
          exact hwx
        linarith [Real.exp_le_exp.mpr this]
      have hnum : Real.exp (-1 / 2) * (1 - Real.exp (-1 / b)) ≤
          Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
            Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1)))) := by
        rw [hfact]
        exact mul_le_mul hexp1 h1_le (by positivity) (Real.exp_pos _).le
      have hden : Real.sinh (Real.pi * ξ / 2) ≤ Real.exp (Real.pi / 2 * σ) * Real.exp (Real.pi / 2 * w) / 2 := by
        calc Real.sinh (Real.pi * ξ / 2) ≤ Real.exp (Real.pi * ξ / 2) / 2 := hsinh_ub
          _ ≤ Real.exp (Real.pi / 2 * (w + σ)) / 2 := by
              gcongr; nlinarith [Real.pi_pos, hξ.2]
          _ = Real.exp (Real.pi / 2 * σ) * Real.exp (Real.pi / 2 * w) / 2 := by
              rw [mul_add, Real.exp_add]; ring_nf
      calc 2 * Real.exp (-1 / 2) * (1 - Real.exp (-1 / b)) * Real.exp (-(Real.pi / 2) * σ) *
            Real.exp (-(Real.pi / 2) * w)
          = (Real.exp (-1 / 2) * (1 - Real.exp (-1 / b))) /
              (Real.exp (Real.pi / 2 * σ) * Real.exp (Real.pi / 2 * w) / 2) := by
            rw [show -(Real.pi / 2) * σ = -(Real.pi / 2 * σ) by ring,
                show -(Real.pi / 2) * w = -(Real.pi / 2 * w) by ring,
                Real.exp_neg, Real.exp_neg]
            field_simp
        _ ≤ (Real.exp (-((w - ξ) ^ 2 / (2 * (2 * a - 1)))) -
              Real.exp (-((w + ξ) ^ 2 / (2 * (2 * a - 1))))) / Real.sinh (Real.pi * ξ / 2) := by
            gcongr; exact le_trans (mul_nonneg (Real.exp_pos _).le h1_exp.le) hnum
    have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint_sub
      measurableSet_Icc hconst_le
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hvol : volume.real (Icc w (w + σ)) = σ := by
      rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [hvol, mul_comm σ] at hmono
    exact le_trans hmono hset_mono
  have hsqrt_n : 1 ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hsub_w : Icc (Real.sqrt n) (Real.sqrt n + 1) ⊆ Ioi (0 : ℝ) := fun w hw => by
    simp only [mem_Icc] at hw
    simp only [mem_Ioi]
    linarith
  have houter_meas : StronglyMeasurable inner := by
    refine StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable ?_)
    fun_prop
  have houter_int : IntegrableOn (fun w : ℝ => w ^ n * Real.exp (-(w ^ 2 / 2)) * inner w) (Ioi 0) := by
    let C1 : ℝ := (2 / (Real.pi * b)) * Real.exp (Real.pi / 4) * (4 / Real.pi)
    let C2 : ℝ := 4 * Real.exp (Real.pi / 4) * (4 / Real.pi)
    have hbound : IntegrableOn (fun w : ℝ => C1 * (w ^ (n + 1) * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) +
        C2 * (w ^ n * Real.exp (-(1 / 2 : ℝ) * w ^ 2))) (Ioi 0) := by
      have h1 : IntegrableOn (fun w : ℝ => C1 * (w ^ (n + 1) * Real.exp (-(1 / 2 : ℝ) * w ^ 2))) (Ioi 0) := by
        have h1' : IntegrableOn (fun w : ℝ => C1 * (w ^ ((n + 1 : ℕ) : ℝ) * Real.exp (-(1 / 2 : ℝ) * w ^ 2))) (Ioi 0) :=
          (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
            (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)])).const_mul C1
        exact h1'.congr_fun (fun w _ => by dsimp; rw [Real.rpow_natCast]) measurableSet_Ioi
      have h2 : IntegrableOn (fun w : ℝ => C2 * (w ^ n * Real.exp (-(1 / 2 : ℝ) * w ^ 2))) (Ioi 0) := by
        have h2' : IntegrableOn (fun w : ℝ => C2 * (w ^ (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * w ^ 2))) (Ioi 0) :=
          (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
            (by linarith [Nat.cast_nonneg (α := ℝ) n])).const_mul C2
        exact h2'.congr_fun (fun w _ => by dsimp; rw [Real.rpow_natCast]) measurableSet_Ioi
      exact h1.add h2
    refine hbound.mono' (((Continuous.stronglyMeasurable (by fun_prop)).mul houter_meas).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_)
    have hw_pos : 0 < w := hw
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hinner_nonneg w hw))]
    have hinner_ub : inner w ≤ C1 * w + C2 := by
      have hint_exp : IntegrableOn (fun ξ : ℝ => (2 * w / (Real.pi * b) + 4) * Real.exp (Real.pi / 4) *
          Real.exp (-(Real.pi / 4) * ξ)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0).const_mul _
      calc inner w
          ≤ ∫ ξ in Ioi (0 : ℝ), (2 * w / (Real.pi * b) + 4) * Real.exp (Real.pi / 4) *
              Real.exp (-(Real.pi / 4) * ξ) :=
            setIntegral_mono_on (hinner_int w hw_pos) hint_exp measurableSet_Ioi fun ξ hξ =>
              hinner_pt_le w ξ hw_pos hξ
        _ = (2 * w / (Real.pi * b) + 4) * Real.exp (Real.pi / 4) *
              ∫ ξ in Ioi (0 : ℝ), Real.exp (-(Real.pi / 4) * ξ) := integral_const_mul _ _
        _ = (2 * w / (Real.pi * b) + 4) * Real.exp (Real.pi / 4) * (4 / Real.pi) := by
            rw [integral_exp_mul_Ioi (by linarith [Real.pi_pos]) 0]
            simp only [mul_zero, Real.exp_zero]
            field_simp
        _ = C1 * w + C2 := by dsimp [C1, C2]; ring
    have hexp_eq : Real.exp (-(w ^ 2 / 2)) = Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by ring_nf
    calc w ^ n * Real.exp (-(w ^ 2 / 2)) * inner w
        ≤ w ^ n * Real.exp (-(1 / 2 : ℝ) * w ^ 2) * (C1 * w + C2) := by
          rw [hexp_eq]; gcongr
      _ = C1 * (w ^ (n + 1) * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) +
            C2 * (w ^ n * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) := by
          rw [pow_succ]; ring
  have hset_mono := setIntegral_mono_set houter_int
    (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => by
      have hw_pos : 0 < w := hw
      exact mul_nonneg (by positivity) (hinner_nonneg w hw))
    hsub_w.eventuallyLE
  have hpt_mono :
      (Real.exp (-1 / 2) * (1 - Real.exp (-1 / b)) * Real.exp (-(Real.pi / 2) * σ) * σ) *
        ∫ w in Icc (Real.sqrt n) (Real.sqrt n + 1),
          w ^ n * Real.exp (-(w ^ 2 / 2)) * (2 * Real.exp (-(Real.pi / 2) * w)) ≤
      ∫ w in Icc (Real.sqrt n) (Real.sqrt n + 1), w ^ n * Real.exp (-(w ^ 2 / 2)) * inner w := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ (houter_int.mono_set hsub_w) measurableSet_Icc fun w hw => ?_
    · have hi : IntegrableOn (fun w : ℝ => w ^ n * Real.exp (-(w ^ 2 / 2)) *
          (2 * Real.exp (-(Real.pi / 2) * w))) (Icc (Real.sqrt n) (Real.sqrt n + 1)) :=
        (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
      exact hi.const_mul _
    · have hw_ge1 : 1 ≤ w := le_trans hsqrt_n hw.1
      have hlb := hinner_lb w hw_ge1
      have hw_nonneg : 0 ≤ w ^ n * Real.exp (-(w ^ 2 / 2)) := by positivity
      calc (Real.exp (-1 / 2) * (1 - Real.exp (-1 / b)) * Real.exp (-(Real.pi / 2) * σ) * σ) *
            (w ^ n * Real.exp (-(w ^ 2 / 2)) * (2 * Real.exp (-(Real.pi / 2) * w)))
          = w ^ n * Real.exp (-(w ^ 2 / 2)) *
              (2 * Real.exp (-1 / 2) * (1 - Real.exp (-1 / b)) * Real.exp (-(Real.pi / 2) * σ) *
                Real.exp (-(Real.pi / 2) * w) * σ) := by ring
        _ ≤ w ^ n * Real.exp (-(w ^ 2 / 2)) * inner w := mul_le_mul_of_nonneg_left hlb hw_nonneg
  have hcore := integral_lower_bound_core n hn
  have hI_lb : c * Real.sqrt (2 * Real.pi) * Real.exp (-d * Real.sqrt n) * Real.sqrt (n.factorial : ℝ) ≤
      |∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite n) * Real.exp (-a * x ^ 2) * Real.tanh x| := by
    have h1 : |(-1 : ℝ) ^ m * ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite n) *
        Real.exp (-a * x ^ 2) * Real.tanh x| =
        |∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite n) * Real.exp (-a * x ^ 2) * Real.tanh x| := by
      rw [abs_mul]; simp
    have h2 : 0 ≤ (1 / Real.sqrt (2 * a - 1)) *
        ∫ w in Ioi (0 : ℝ), w ^ n * Real.exp (-(w ^ 2 / 2)) * inner w :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun w hw => by
        have hw_pos : 0 < w := hw
        exact mul_nonneg (by positivity) (hinner_nonneg w hw))
    rw [← h1, hrep, abs_of_nonneg h2]
    have hσ_eq : Real.sqrt (2 * a - 1) = σ := by rw [h2a]
    rw [hσ_eq]
    have hcalc : c * Real.sqrt (2 * Real.pi) * Real.exp (-d * Real.sqrt n) * Real.sqrt (n.factorial : ℝ) =
        (1 / σ) * ((Real.exp (-1 / 2) * (1 - Real.exp (-1 / b)) * Real.exp (-(Real.pi / 2) * σ) * σ) *
          (2 * Real.exp (-1 - Real.pi / 2) * Real.exp (-(2 + Real.pi / 2) * Real.sqrt n) *
            Real.sqrt (n.factorial : ℝ))) := by
      dsimp [c, d]
      have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hσne : σ ≠ 0 := hσ.ne'
      field_simp
    rw [hcalc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_left hcore (by positivity)) (le_trans hpt_mono hset_mono)
  unfold coefficient
  rw [abs_div, abs_of_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))),
    le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))]
  calc c * Real.exp (-d * Real.sqrt (n : ℝ)) * (Real.sqrt (n.factorial : ℝ) * Real.sqrt (2 * Real.pi))
      = c * Real.sqrt (2 * Real.pi) * Real.exp (-d * Real.sqrt n) * Real.sqrt (n.factorial : ℝ) := by ring
    _ ≤ |∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite n) * Real.exp (-a * x ^ 2) * Real.tanh x| := hI_lb

end OMA.P_mo_342097

theorem OMA.solution : type_of% @OMA.S_mo_342097.main := by
  intro a ha
  have hmain : ∀ c d : ℝ, 0 < c → 0 < d →
      (∀ m : ℕ, coefficient a (2 * m) = 0) →
      (∀ m : ℕ, c * Real.exp (-d * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ≤
        |coefficient a (2 * m + 1)|) →
      (∀ (ε : ℝ), 0 ≤ ε → ∀ n : ℕ,
        (c * Real.exp (-d * (n : ℝ) ^ (1 / 2 + ε)) ≤ |coefficient a n|) ↔ Odd n) := by
    intro c d hc hd heven hodd ε hε n
    constructor
    · intro hle
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      obtain ⟨m, hm⟩ := hnot
      rw [hm, ← two_mul, heven m, abs_zero] at hle
      have hpos : 0 < c * Real.exp (-d * ((2 * m : ℕ) : ℝ) ^ (1 / 2 + ε)) :=
        mul_pos hc (Real.exp_pos _)
      linarith
    · rintro ⟨m, rfl⟩
      have h1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m + 1)
      have hrpow : Real.sqrt ((2 * m + 1 : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ (1 / 2 + ε) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      have hexp : Real.exp (-d * ((2 * m + 1 : ℕ) : ℝ) ^ (1 / 2 + ε)) ≤
          Real.exp (-d * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) := by
        rw [Real.exp_le_exp]
        nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left hexp hc.le) (hodd m)
  rcases eq_or_lt_of_le ha with rfl | ha_gt
  · refine ⟨2 * Real.exp (-1 - Real.pi / 2), 2 + Real.pi / 2, by positivity, by positivity,
      OMA.P_mo_342097.coefficient_even_eq_zero _, OMA.P_mo_342097.bound_half, ?_⟩
    exact hmain _ _ (by positivity) (by positivity)
      (OMA.P_mo_342097.coefficient_even_eq_zero _) OMA.P_mo_342097.bound_half
  · obtain ⟨c, d, hc, hd, hodd⟩ := OMA.P_mo_342097.bound_gt_half ha_gt
    refine ⟨c, d, hc, hd, OMA.P_mo_342097.coefficient_even_eq_zero a, hodd, ?_⟩
    exact hmain c d hc hd (OMA.P_mo_342097.coefficient_even_eq_zero a) hodd
