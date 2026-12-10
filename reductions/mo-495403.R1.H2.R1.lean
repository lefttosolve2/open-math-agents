import OMAReductions.R_mo_495403_R1

/-!
The two remaining hypotheses are the separate harmonic connection formulas of
Sun and Zhou (arXiv:2602.12091, (2.30)–(2.31)). The reduction proves the derivative
expansion, its Lambert-series form, and the duplication and conjugation identities
that combine their two formulas at the quarter turn.
-/

namespace OMA.R_mo_495403_R1_H2_R1

open Complex Real Filter
open scoped Topology ComplexConjugate

private noncomputable def coefficient (n : ℕ) : ℝ := ∑ d ∈ n.divisors, 1 / (d : ℝ) ^ 3

private noncomputable def qParameter (z : ℂ) : ℂ := Complex.exp (2 * π * I * z)

private noncomputable def F (z : ℂ) : ℂ :=
  ∑' n : ℕ, (coefficient n : ℂ) * qParameter z ^ n

private noncomputable def fourier (q : ℂ) : ℂ :=
  ∑' n : ℕ, (coefficient n : ℂ) * n * q ^ n

private noncomputable def kernel (z : ℂ) : ℂ := z / (1 - z) ^ 2

/-- Lambert series for the normalized derivative of `F`. -/
private noncomputable def L (q : ℂ) : ℂ :=
  ∑' n : ℕ+, kernel (q ^ (n : ℕ)) / ((n : ℕ) : ℂ) ^ 2

private theorem coefficient_bound (n : ℕ) : |coefficient n| ≤ (n : ℝ) := by
  unfold coefficient
  rw [abs_of_nonneg (Finset.sum_nonneg fun d _ => by positivity)]
  calc
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have h : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      exact div_le_self (by norm_num) (one_le_pow₀ h)
    _ ≤ (n : ℝ) := by
      simpa using (show (n.divisors.card : ℝ) ≤ n by exact_mod_cast n.card_divisors_le_self)

private theorem fourier_summable {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (coefficient n : ℂ) * n * q ^ n) := by
  refine (summable_pow_mul_geometric_of_norm_lt_one 2 (show ‖‖q‖‖ < 1 by simpa using hq)).of_norm_bounded ?_
  intro n
  simp only [norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs, pow_two]
  gcongr
  exact coefficient_bound n

private theorem hasDerivAt_F (z : ℂ) (hz : 0 < z.im) :
    HasDerivAt F (2 * π * I * fourier (qParameter z)) z := by
  let a : ℂ := 2 * π * I
  let g (n : ℕ) (w : ℂ) := (coefficient n : ℂ) * Complex.exp (a * w) ^ n
  let r := Real.exp (-π * z.im)
  let U := {w : ℂ | z.im / 2 < w.im}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hzU : z ∈ U := by change z.im / 2 < z.im; linarith
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hz
  have hm : Summable fun n : ℕ => (n : ℝ) * r ^ n := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hr)
  have hg (n : ℕ) : DifferentiableOn ℂ (g n) U := by dsimp [g]; fun_prop
  have hbound (n : ℕ) (w : ℂ) (hw : w ∈ U) : ‖g n w‖ ≤ (n : ℝ) * r ^ n := by
    simp only [g, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul (coefficient_bound n) _ (by positivity) (by positivity)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    change z.im / 2 < w.im at hw
    simp [a, mul_re, mul_im]
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hw)]
  have hd := (Complex.differentiableOn_tsum_of_summable_norm hm hg hU hbound).differentiableAt
    (hU.mem_nhds hzU)
  have hs := Complex.hasSum_deriv_of_summable_norm hm hg hU hbound hzU
  have term (n : ℕ) : deriv (g n) z = a * ((coefficient n : ℂ) * n * qParameter z ^ n) := by
    have he (w : ℂ) : Complex.exp (a * w) ^ n = Complex.exp ((a * n) * w) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hdexp : deriv (fun w : ℂ => Complex.exp ((a * n) * w)) z =
        Complex.exp ((a * n) * z) * (a * n) := by
      simpa using! (((hasDerivAt_id z).const_mul (a * n)).cexp).deriv
    simp only [g, qParameter, ← show a = 2 * π * I from rfl, he, deriv_const_mul_field, hdexp]
    ring
  simp_rw [term] at hs
  have hder := hd.hasDerivAt
  change HasDerivAt F _ z at hder
  simpa only [F, fourier, a, tsum_mul_left, ← hs.tsum_eq] using! hder

private noncomputable def doubleTerm (q : ℂ) (a b : ℕ) : ℂ :=
  ((b : ℂ) / (a : ℂ) ^ 2) * q ^ (a * b)

private theorem double_summable {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ+ × ℕ+ => doubleTerm q p.1 p.2) := by
  refine (summable_prod_mul_pow 1 (r := ‖q‖) (by simpa using hq)).of_norm_bounded ?_
  intro p
  have ha : (1 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast p.1.pos
  simp only [doubleTerm, norm_mul, norm_pow, norm_div, Complex.norm_natCast, pow_one]
  exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) (one_le_pow₀ ha)) (by positivity)

private theorem fiber_sum {q : ℂ} (n : ℕ+) :
    (∑ x ∈ (n : ℕ).divisorsAntidiagonal, doubleTerm q x.1 x.2) =
      (coefficient n : ℂ) * (n : ℕ) * q ^ (n : ℕ) := by
  rw [← Nat.map_div_right_divisors, Finset.sum_map]
  simp only [coefficient, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_natCast, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hcast : (d : ℂ) * ((n : ℕ) / d : ℕ) = (n : ℕ) := by exact_mod_cast hmul
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  change doubleTerm q d ((n : ℕ) / d) = _
  rw [doubleTerm, hmul, ← hcast]
  field_simp [hd0]

private theorem fourier_eq_L {q : ℂ} (hq : ‖q‖ < 1) : fourier q = L q := by
  let g (p : ℕ+ × ℕ+) := doubleTerm q p.1 p.2
  let e := sigmaAntidiagonalEquivProd
  have hg : Summable g := double_summable hq
  have he : Summable (g ∘ e) := e.summable_iff.mpr hg
  have hfib : (∑' p : ℕ+ × ℕ+, g p) = fourier q := by
    rw [← e.tsum_eq g]
    change (∑' x, (g ∘ e) x) = _
    rw [he.tsum_sigma]
    unfold fourier
    rw [← tsum_pnat_eq_tsum_of_eq_zero (f := fun n : ℕ => (coefficient n : ℂ) * n * q ^ n) (by simp)]
    apply tsum_congr
    intro n
    rw [tsum_fintype]
    change (∑ x : (n : ℕ).divisorsAntidiagonal, doubleTerm q x.1.1 x.1.2) = _
    rw [Finset.univ_eq_attach]
    rw [Finset.sum_attach _ (fun x : ℕ × ℕ => doubleTerm q x.1 x.2)]
    exact fiber_sum n
  have hrows : (∑' p : ℕ+ × ℕ+, g p) = L q := by
    rw [hg.tsum_prod]
    unfold L
    apply tsum_congr
    intro n
    let w := q ^ (n : ℕ)
    have hw : ‖w‖ < 1 := by
      rw [show w = q ^ (n : ℕ) from rfl, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq n.pos.ne'
    change (∑' b : ℕ+, ((b : ℕ) : ℂ) / ((n : ℕ) : ℂ)^2 * q ^ ((n : ℕ) * (b : ℕ))) = _
    simp only [pow_mul, ← show w = q ^ (n : ℕ) from rfl]
    simp_rw [show ∀ b : ℕ+, ((b : ℕ) : ℂ) / ((n : ℕ) : ℂ)^2 * w ^ (b : ℕ) =
      (((b : ℕ) : ℂ) * w ^ (b : ℕ)) / ((n : ℕ) : ℂ)^2 from fun b => by ring]
    rw [tsum_div_const, tsum_pnat_eq_tsum_of_eq_zero (f := fun b : ℕ => (b : ℂ) * w ^ b) (by simp)]
    rw [tsum_coe_mul_geometric_of_norm_lt_one hw]
    rfl
  exact hfib.symm.trans hrows

private theorem lambert_summable {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ+ => kernel (q ^ (n : ℕ)) / ((n : ℕ) : ℂ) ^ 2) := by
  let r := ‖q‖
  have hr : 0 ≤ r := norm_nonneg _
  have hd : 0 < 1 - r := by linarith
  have hs : Summable (fun n : ℕ => r ^ n / (1 - r) ^ 2) :=
    (summable_geometric_of_lt_one hr hq).div_const _
  have hs' : Summable (fun n : ℕ+ => r ^ (n : ℕ) / (1 - r) ^ 2) := hs.subtype (0 < ·)
  refine hs'.of_norm_bounded ?_
  intro n
  have ha : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  have hb : r ^ (n : ℕ) ≤ r := by
    simpa only [pow_one] using pow_le_pow_of_le_one hr hq.le n.pos
  have hc : 1 - r ≤ ‖1 - q ^ (n : ℕ)‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) (q ^ (n : ℕ))
    simp only [norm_one, norm_pow] at hh
    linarith
  simp only [kernel, norm_div, norm_pow, Complex.norm_natCast]
  refine (div_le_self (by positivity) (one_le_pow₀ ha)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hd _) (pow_le_pow_left₀ hd.le hc _)

private theorem split_even_odd {f : ℕ → ℂ} (hf : Summable f) :
    (∑' n, f n) = (∑' n, f (n * 2)) + (∑' n, f (n * 2 + 1)) := by
  let e := (Nat.divModEquiv 2).symm
  have he : Summable (f ∘ e) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f]
  change (∑' p, (f ∘ e) p) = _
  rw [he.tsum_prod]
  have heven : Summable (fun n => f (n * 2)) :=
    hf.comp_injective (fun i j h => by omega)
  have hodd : Summable (fun n => f (n * 2 + 1)) :=
    hf.comp_injective (fun i j h => by omega)
  simp only [Function.comp_apply, e, Nat.divModEquiv_symm_apply, tsum_fintype, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, add_zero]
  exact heven.tsum_add hodd

private theorem kernel_add_neg {q : ℂ} (hq : ‖q‖ < 1) :
    kernel q + kernel (-q) = 4 * kernel (q ^ 2) := by
  have h₁ := (isUnit_one_sub_of_norm_lt_one hq).ne_zero
  have h₂ : 1 - -q ≠ 0 := (isUnit_one_sub_of_norm_lt_one (by simpa only [norm_neg] using hq)).ne_zero
  have hq₂ : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have h₄ := (isUnit_one_sub_of_norm_lt_one hq₂).ne_zero
  unfold kernel
  field_simp [h₁, h₂, h₄]
  ring

private theorem lambert_even_odd {q : ℂ} (hq : ‖q‖ < 1) :
    L q = (1 / 4 : ℂ) * L (q ^ 2) +
      ∑' n : ℕ, kernel (q ^ (n * 2 + 1)) / ((n * 2 + 1 : ℕ) : ℂ) ^ 2 := by
  let f (n : ℕ) : ℂ := kernel (q ^ n) / (n : ℂ) ^ 2
  have hf : Summable (fun n : ℕ => f (n + 1)) :=
    (summable_pnat_iff_summable_succ).mp (lambert_summable hq)
  calc
    L q = ∑' n : ℕ, f (n + 1) := tsum_pnat_eq_tsum_succ (f := f)
    _ = (∑' n : ℕ, f (n * 2 + 1)) + (∑' n : ℕ, f (n * 2 + 1 + 1)) := split_even_odd hf
    _ = _ := by
      rw [add_comm]
      congr 1
      let g (n : ℕ) : ℂ := kernel ((q ^ 2) ^ n) / (n : ℂ) ^ 2
      change (∑' n : ℕ, f (n * 2 + 1 + 1)) = (1 / 4 : ℂ) * ∑' n : ℕ+, g n
      rw [tsum_pnat_eq_tsum_succ (f := g), ← tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp only [f, g]
      rw [show n * 2 + 1 + 1 = 2 * (n + 1) by omega, pow_mul]
      push_cast
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
      field_simp [hn]
      ring

private noncomputable def oddL (q : ℂ) : ℂ :=
  ∑' n : ℕ, kernel (q ^ (n * 2 + 1)) / ((n * 2 + 1 : ℕ) : ℂ) ^ 2

private theorem odd_summable {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => kernel (q ^ (n * 2 + 1)) / ((n * 2 + 1 : ℕ) : ℂ) ^ 2) := by
  let f (n : ℕ) : ℂ := kernel (q ^ n) / (n : ℂ) ^ 2
  have hs : Summable (fun n : ℕ => f (n + 1)) :=
    (summable_pnat_iff_summable_succ (f := f)).mp (lambert_summable hq)
  have hinj : Function.Injective (fun n : ℕ => n * 2) := by
    intro i j h
    change i * 2 = j * 2 at h
    omega
  exact hs.comp_injective hinj

private theorem odd_add_neg {q : ℂ} (hq : ‖q‖ < 1) : oddL q + oddL (-q) = 4 * oddL (q ^ 2) := by
  have hneg : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  unfold oddL
  rw [← (odd_summable hq).tsum_add (odd_summable hneg), ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hq' : ‖q ^ (n * 2 + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  have hpow : (-q) ^ (n * 2 + 1) = -(q ^ (n * 2 + 1)) := by
    rw [pow_succ, pow_succ, mul_comm n 2, pow_mul, pow_mul, neg_pow_two]
    ring
  have hsquare : (q ^ (n * 2 + 1)) ^ 2 = (q ^ 2) ^ (n * 2 + 1) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [hpow]
  rw [← add_div, kernel_add_neg hq', hsquare]
  ring

private theorem duplication_algebra (a b c d x y z : ℂ)
    (ha : a = 1/4*c + x) (hb : b = 1/4*c + y) (hc : c = 1/4*d + z)
    (hxy : x + y = 4*z) : a + b = 9/2*c - d := by
  linear_combination ha + hb - 4 * hc + hxy

/-- Two-dissection of the Lambert series on the open unit disk. -/
private theorem duplication {q : ℂ} (hq : ‖q‖ < 1) :
    L q + L (-q) = (9 / 2 : ℂ) * L (q ^ 2) - L (q ^ 4) := by
  have hneg : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hq₂ : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have ha : L q = 1/4 * L (q ^ 2) + oddL q := lambert_even_odd hq
  have hb : L (-q) = 1/4 * L (q ^ 2) + oddL (-q) := by
    simpa only [neg_pow_two, oddL] using lambert_even_odd hneg
  have hc : L (q ^ 2) = 1/4 * L (q ^ 4) + oddL (q ^ 2) := by
    simpa only [← pow_mul, oddL] using lambert_even_odd hq₂
  exact duplication_algebra _ _ _ _ _ _ _ ha hb hc (odd_add_neg hq)

private theorem L_conj (q : ℂ) : L (conj q) = conj (L q) := by
  simp only [L, kernel, Complex.conj_tsum, map_div₀, map_pow, map_sub, map_one, Complex.conj_natCast]

private noncomputable def r (y : ℝ) : ℝ := Real.exp (-2 * π * y)

private noncomputable def u (y : ℝ) : ℂ := (r y : ℂ) * I

private noncomputable def v (y : ℝ) : ℂ := (r y : ℂ) ^ 2

private theorem quarter_parameter (y : ℝ) : qParameter (1 / 4 + (y : ℂ) * I) = u y := by
  unfold qParameter u r
  rw [show (2 * π * I : ℂ) * (1 / 4 + (y : ℂ) * I) =
    (-2 * π * y : ℝ) + (π / 2 * I : ℂ) by push_cast; linear_combination 2 * π * y * I_mul_I,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← Complex.ofReal_exp]

private theorem r_norm_lt_one {y : ℝ} (hy : 0 < y) : ‖(r y : ℂ)‖ < 1 := by
  rw [r, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hy

private theorem derivative_im {y : ℝ} (hy : 0 < y) :
    (deriv F (1 / 4 + (y : ℂ) * I)).im = 2 * π * (L (u y)).re := by
  have hu : ‖u y‖ < 1 := by simpa only [u, norm_mul, norm_I, mul_one] using r_norm_lt_one hy
  have hz : 0 < (1 / 4 + (y : ℂ) * I).im := by simpa [add_im, mul_im] using hy
  rw [(hasDerivAt_F _ hz).deriv, quarter_parameter, fourier_eq_L hu]
  simp [mul_im, mul_re]

private theorem quarter_relation {y : ℝ} (hy : 0 < y) :
    8 * (L (v y)).re - 4 * (L (v y ^ 2)).re + 8 * (L (v y ^ 4)).re -
      136 * (-8 * (L (-v y)).re + 2 * (L (v y ^ 2)).re) = 480 * (L (u y)).re := by
  have hu : ‖u y‖ < 1 := by simpa only [u, norm_mul, norm_I, mul_one] using r_norm_lt_one hy
  have hv : ‖v y‖ < 1 := by
    rw [v, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (r_norm_lt_one hy) (by decide)
  have hsq : u y ^ 2 = -v y := by rw [u, v, mul_pow, I_sq, mul_neg_one]
  have hfour : u y ^ 4 = v y ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq, neg_pow_two]
  have hconj : conj (u y) = -u y := by simp [u]
  have real_mul (z : ℂ) : ((9 / 2 : ℂ) * z).re = (9 / 2 : ℝ) * z.re := by
    rw [show (9 / 2 : ℂ) = ((9 / 2 : ℝ) : ℂ) by norm_num]
    simp [Complex.mul_re]
  have h := congrArg Complex.re (duplication hv)
  have h' := congrArg Complex.re (duplication hu)
  change (L (v y) + L (-v y)).re = ((9 / 2 : ℂ) * L (v y ^ 2) - L (v y ^ 4)).re at h
  change (L (u y) + L (-u y)).re = ((9 / 2 : ℂ) * L (u y ^ 2) - L (u y ^ 4)).re at h'
  rw [hsq, hfour, ← hconj, L_conj] at h'
  simp only [add_re, sub_re, real_mul, conj_re] at h h'
  linear_combination 8 * h - 240 * h'

private noncomputable def X (y : ℝ) : ℝ :=
  let τ : ℂ := 4 * y * I
  let b := ((jacobiTheta (τ + 1)).re / (jacobiTheta τ).re) ^ 4
  4 * b * (1 - b)

private noncomputable def C (n : ℕ) : ℝ := ((2*n).choose n : ℝ) ^ 3 / 64 ^ n

private noncomputable def harmonic2 (n : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ)^2

private noncomputable def A (y : ℝ) : ℝ := ∑' n : ℕ, C n * X y ^ n

/-- Sun and Zhou's formula (2.30) with its normalizing sum multiplied out. -/
def H1 : Prop := ∀ y : ℝ, 1 / 4 < y →
  HasSum (fun n : ℕ => C n * (harmonic2 (2 * n) - harmonic2 n / 4) * X y ^ n)
    (A y * (-8 * (L (-v y)).re + 2 * (L (v y ^ 2)).re))

/-- Sun and Zhou's formula (2.31) with its normalizing sum multiplied out. -/
def H2 : Prop := ∀ y : ℝ, 1 / 4 < y →
  HasSum (fun n : ℕ => C n * harmonic2 n * X y ^ n)
    (A y * (8 * (L (v y)).re - 4 * (L (v y ^ 2)).re + 8 * (L (v y ^ 4)).re))

theorem main : H1 → H2 → OMA.R_mo_495403_R1.H2 := by
  intro hfirst hsecond y hy
  change (∑' n : ℕ, C n * (35 * harmonic2 n - 136 * harmonic2 (2 * n)) * X y ^ n) =
    A y * (240 / π) * (deriv F (1 / 4 + (y : ℂ) * I)).im
  have h := (hsecond y hy).sub ((hfirst y hy).mul_left 136)
  simp_rw [show ∀ n : ℕ, C n * harmonic2 n * X y ^ n -
      136 * (C n * (harmonic2 (2 * n) - harmonic2 n / 4) * X y ^ n) =
      C n * (35 * harmonic2 n - 136 * harmonic2 (2 * n)) * X y ^ n from fun n => by ring] at h
  rw [h.tsum_eq, derivative_im (by linarith : 0 < y)]
  have hq := quarter_relation (by linarith : 0 < y)
  rw [show A y * (240 / π) * (2 * π * (L (u y)).re) = A y * (480 * (L (u y)).re) by
    field_simp [Real.pi_ne_zero]
    ring, ← hq]
  ring

end OMA.R_mo_495403_R1_H2_R1
