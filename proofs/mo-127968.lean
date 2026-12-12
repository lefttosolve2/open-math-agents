import OMAStatements.S_mo_127968

namespace OMA.S_mo_127968
open Real MeasureTheory
noncomputable section

private lemma weight_formula (r : ℝ) (j k : ℕ) :
    w r j * d r j ^ k = 1 / (j + 1 : ℝ) ^ (1 + r * (k + 1 : ℝ)) := by
  have h : 0 < (j + 1 : ℝ) := by positivity
  unfold w d
  rw [div_mul_eq_mul_div, ← Real.rpow_mul_natCast h.le, ← Real.rpow_add h,
    show -r + -r * k = -(r * (k + 1 : ℝ)) by ring, Real.rpow_neg h.le,
    Real.rpow_add h, Real.rpow_one]
  simp [div_eq_mul_inv, mul_comm]

private lemma summable_weights {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Summable (fun j => w r j * d r j ^ k) := by
  simp_rw [weight_formula]
  have h : 1 < 1 + r * (k + 1 : ℝ) := by exact lt_add_of_pos_right _ (by positivity)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.mpr h)

private lemma dirichlet {r : ℝ} (hr : 0 < r) (J k : ℕ) :
    riemannZeta (↑(1 + r * (k + 1 : ℝ)) : ℂ) =
    ↑((∑ j ∈ Finset.range J, w r j * d r j ^ k) + coeff r J k) := by
  have h : 1 < 1 + r * (k + 1 : ℝ) := by exact lt_add_of_pos_right _ (by positivity)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using h), coeff,
    (summable_weights hr k).sum_add_tsum_nat_add J, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [weight_formula, Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

private lemma transform {r : ℝ} (hr : 0 < r) (k : ℕ) :
    let h := r * (k + 1 : ℝ);
    -riemannZeta (-(h : ℂ)) / (k + 1 : ℂ) =
      ↑(Real.Gamma h * ((2 * π) ^ (-r)) ^ (k+1) * (r / π) *
        (phase r ^ (k+1)).im * coeff r 0 k) := by
  intro h
  have hp : 0 < h := by unfold h; positivity
  have hs : ∀ n : ℕ, (↑(1 + h) : ℂ) ≠ -n := by
    intro n heq
    apply_fun Complex.re at heq
    simp at heq
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : (↑(1 + h) : ℂ) ≠ 1 := by
    rw [← Complex.ofReal_one, Ne, Complex.ofReal_inj]
    linarith
  have hz : riemannZeta (↑(1 + h) : ℂ) = ↑(coeff r 0 k) := by
    simpa only [Finset.range_zero, Finset.sum_empty, zero_add, h] using dirichlet hr 0 k
  have he := riemannZeta_one_sub hs ht
  rw [show (1 : ℂ) - ↑(1 + h) = -↑h by push_cast; ring, hz, Complex.Gamma_ofReal,
    ← Complex.ofReal_neg (1 + h), show ((2 : ℂ) * ↑π) = ↑(2 * π) by norm_num] at he
  have hθ : (phase r ^ (k+1)).im = Real.sin (π * h / 2) := by
    rw [phase, ← Complex.exp_nat_mul,
      show ((↑(k+1 : ℕ) : ℂ) * (↑(π*r/2) * Complex.I)) =
        ↑(π*h/2) * Complex.I by unfold h; push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  have hc : Complex.cos (↑π * ↑(1+h) / 2) = ↑(-Real.sin (π*h/2)) := by
    rw [show (↑π * ↑(1+h) / 2 : ℂ) = ↑(π*h/2 + π/2) by push_cast; ring,
      ← Complex.ofReal_cos, Real.cos_add_pi_div_two]
  have hpow : (2*π) ^ (-(1+h)) =
      ((2*π)^(-r)) ^ (k+1) / (2*π) := by
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_sub_one (by positivity)]
    congr 1
    unfold h
    push_cast
    ring
  rw [he, hθ, hc, ← Complex.ofReal_cpow (by positivity), hpow, add_comm (1:ℝ) h,
    Real.Gamma_add_one hp.ne']
  have hπ : (↑π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk : (↑k : ℂ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero k
  unfold h
  push_cast
  field_simp

private lemma dpos (r : ℝ) (j : ℕ) : 0 < d r j := by unfold d; positivity
private lemma wpos (r : ℝ) (j : ℕ) : 0 < w r j := by unfold w d; positivity
private lemma wsum {r : ℝ} (hr : 0 < r) (J : ℕ) : Summable (fun j => w r (j + J)) := by
  apply (summable_nat_add_iff J).2
  simpa using summable_weights hr 0
private lemma dle {r : ℝ} (hr : 0 < r) (n J : ℕ) : d r (n+J) ≤ d r J := by
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hr.le)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma accelerated {r : ℝ} (hr : 0 < r) (z : ℂ) (J : ℕ) (hz : ‖z‖ * d r J < 1) :
    HasSum (fun k : ℕ => ↑(coeff r J k) * z ^ (k+1)) (∑' n, mode r z (n+J)) ∧
    ((∑' j, (mode r z j).im) = (∑ j ∈ Finset.range J, (mode r z j).im) +
      (∑' k : ℕ, ↑(coeff r J k) * z ^ (k+1)).im) ∧
    ∀ k : ℕ, ‖↑(coeff r J k) * z ^ (k+1)‖ ≤
      coeff r J 0 * ‖z‖ * (‖z‖ * d r J) ^ k := by
  let q := ‖z‖ * d r J
  let b (k n : ℕ) := (w r (n+J) : ℂ) * z * ((d r (n+J) : ℂ) * z) ^ k
  have hq : 0 ≤ q := mul_nonneg (norm_nonneg _) (dpos r J).le
  have hn (n : ℕ) : ‖(d r (n+J) : ℂ) * z‖ ≤ q := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (dpos _ _), mul_comm]
    exact mul_le_mul_of_nonneg_left (dle hr n J) (norm_nonneg _)
  have maj (k n : ℕ) : ‖b k n‖ ≤ q ^ k * (w r (n+J) * ‖z‖) := by
    unfold b
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (wpos _ _), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hn n) k)
      (mul_nonneg (wpos _ _).le (norm_nonneg _))
  have hs := (wsum hr J).mul_right ‖z‖
  have hk (k : ℕ) : ∑' n, b k n = ↑(coeff r J k) * z ^ (k+1) := by
    rw [coeff, Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    unfold b
    rw [pow_succ, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hb : Summable (Function.uncurry b) :=
    ((summable_geometric_of_lt_one hq hz).mul_of_nonneg hs (fun k => pow_nonneg hq k)
      (fun n => mul_nonneg (wpos _ _).le (norm_nonneg _))).of_norm_bounded
        (fun p => maj p.1 p.2)
  have hn' (n : ℕ) : ∑' k, b k n = mode r z (n+J) := by
    unfold b mode
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one ((hn n).trans_lt hz), div_eq_mul_inv]
  have hall : HasSum (fun k : ℕ => ↑(coeff r J k) * z ^ (k+1)) (∑' n, mode r z (n+J)) := by
    simp_rw [← hk]
    refine hb.prod.hasSum_iff.mpr ?_
    change ∑' k, ∑' n, b k n = _
    rw [← hb.tsum_comm]
    exact tsum_congr hn'
  refine ⟨hall, ?_, ?_⟩
  · have hsm : Summable (fun n => mode r z (n + J)) := by
      simp_rw [← hn']
      exact hb.prod_symm.prod
    have hfull : Summable (mode r z) := (summable_nat_add_iff J).mp hsm
    rw [hall.tsum_eq, Complex.im_tsum hsm]
    exact ((Complex.hasSum_im hfull.hasSum).summable.sum_add_tsum_nat_add J).symm
  · intro k
    rw [← hk]
    have hh := (hs.mul_left (q ^ k)).of_norm_bounded (maj k)
    refine (norm_tsum_le_tsum_norm hh.norm).trans ?_
    refine (hh.norm.tsum_le_tsum (maj k) (hs.mul_left _)).trans ?_
    rw [tsum_mul_left, tsum_mul_right, coeff]
    simp only [pow_zero, mul_one]
    exact le_of_eq (mul_comm _ _)

private lemma phase_bound (r x : ℝ) :
    |(phase r).im| ≤ ‖1 - (↑x : ℂ) * phase r‖ := by
  have h := Complex.abs_im_le_norm ((1 - (↑x : ℂ) * phase r) * (starRingEnd ℂ) (phase r))
  have h1 : ‖phase r‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, Complex.norm_conj, h1, mul_one] at h
  have he : ((1 - (↑x : ℂ) * phase r) * (starRingEnd ℂ) (phase r)).im = -(phase r).im := by
    simp only [Complex.mul_im, Complex.conj_im, Complex.conj_re, Complex.sub_im,
      Complex.sub_re, Complex.one_im, Complex.one_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.mul_re]
    ring
  rwa [he, abs_neg] at h

private lemma mode_bound (r a : ℝ) (ha : 0 ≤ a) (j : ℕ) :
    ‖(mode r (↑a * phase r) j).im‖ ≤ w r j * (a / |(phase r).im|) := by
  rw [Real.norm_eq_abs]
  by_cases h : (phase r).im = 0
  · simp [mode, Complex.div_im, h]
  refine (Complex.abs_im_le_norm _).trans ?_
  have hn : ‖phase r‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [mode, norm_div, norm_mul, norm_mul, hn, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (wpos _ _), abs_of_nonneg ha,
    ← mul_assoc (d r j : ℂ), ← Complex.ofReal_mul, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg (wpos _ _).le ha)
    (abs_pos.mpr h) (phase_bound _ _)

private lemma laplace {r : ℝ} (hr : 0 < r) : IntegrableOn (integrand r) (Set.Ioi 0) := by
  have hm : Measurable (kernel r) := by
    unfold kernel
    apply Measurable.tsum
    intro n
    unfold mode amplitude
    fun_prop
  have hi : Measurable (integrand r) := by unfold integrand; fun_prop
  let c := r / π * ((∑' j, w r j) * ((2*π)^(-r) / |(phase r).im|))
  refine ((Real.GammaIntegral_convergent hr).const_mul c).mono' hi.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have ha : 0 ≤ amplitude r t := by unfold amplitude; positivity
  have hs : Summable (fun j => w r j * (amplitude r t / |(phase r).im|)) :=
    (show Summable (w r) by simpa using wsum hr 0).mul_right _
  have hle : ‖kernel r t‖ ≤ (∑' j, w r j) * (amplitude r t / |(phase r).im|) := by
    rw [kernel, ← tsum_mul_right]
    have hsum := hs.of_norm_bounded (mode_bound r _ ha)
    exact (norm_tsum_le_tsum_norm hsum.norm).trans
      (hsum.norm.tsum_le_tsum (mode_bound r _ ha) hs)
  rw [integrand, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ r / π),
    Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp (-t) / t)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity))
    (by positivity : 0 ≤ r / π)).trans ?_
  dsimp [c, amplitude]
  rw [Real.rpow_sub_one ht'.ne']
  exact le_of_eq (by ring)

end
end OMA.S_mo_127968

open OMA.S_mo_127968 in
theorem OMA.solution : type_of% @OMA.S_mo_127968.main := by
  intro r hr
  exact ⟨transform hr, dirichlet hr, accelerated hr, laplace hr⟩
