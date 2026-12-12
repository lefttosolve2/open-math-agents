import OMAStatements.S_mo_361148

namespace OMA.S_mo_361148
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- Layer cake against N t^(N-1) integrates the exponential tail to 2 N!.
private lemma moments {z : Ω → ℝ} (hz : ∀ x, 0 ≤ z x) (hm : Measurable z)
    (ht : ∀ t : ℝ, 0 < t → μ.real {x | t ≤ z x} ≤ 2 * Real.exp (-t))
    (N : ℕ) (hN : 0 < N) :
    (∫ x, z x ^ N ∂μ) ≤ 2 * (N:ℝ) ^ N := by
  cases N with
  | zero => omega
  | succ m =>
    let w := fun t : ℝ => ((m:ℝ)+1) * t^m
    have hw (t : ℝ) : (∫ s in (0:ℝ)..t, w s) = t^(m+1) := by
      dsimp [w]
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
        sub_zero, mul_div_cancel₀ _ (by positivity)]
    have hl := lintegral_comp_eq_lintegral_meas_le_mul (g := w) μ
      (Eventually.of_forall hz) hm.aemeasurable
      (fun _ _ => (show Continuous w by unfold w; fun_prop).intervalIntegrable _ _)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
          have := (show 0 < t from ht')
          unfold w
          positivity)
    simp_rw [hw] at hl
    let b := fun t : ℝ => 2 * ((m:ℝ)+1) * (Real.exp (-t) * t ^ m)
    have hb : IntegrableOn b (Ioi 0) := by
      have hi := Real.GammaIntegral_convergent (show 0 < (m:ℝ)+1 by positivity)
      simpa only [IntegrableOn, b, add_sub_cancel_right, Real.rpow_natCast] using
        hi.const_mul (2*((m:ℝ)+1))
    have hpos : 0 ≤ᵐ[volume.restrict (Ioi 0)] b := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      change 0 ≤ b t
      have := (show 0 < t from ht')
      unfold b
      positivity
    have hle : (∫ x, z x ^ (m+1) ∂μ) ≤ ∫ t in Ioi 0, b t := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => pow_nonneg (hz x) _)
          ((hm.pow_const _).aestronglyMeasurable), hl,
        integral_eq_lintegral_of_nonneg_ae hpos hb.aestronglyMeasurable]
      apply ENNReal.toReal_mono hb.lintegral_lt_top.ne
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      have he : b t = (2 * Real.exp (-t)) * w t := by unfold b w; ring
      rw [he, ENNReal.ofReal_mul (show 0 ≤ 2 * Real.exp (-t) by positivity)]
      apply mul_le_mul_left
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (ht t ht')
    have he : (∫ t in Ioi 0, b t) = 2 * ((m+1).factorial:ℝ) := by
      have h := Real.Gamma_eq_integral (show 0 < (m:ℝ)+1 by positivity)
      simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
      unfold b
      rw [integral_const_mul, ← h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      ring
    rw [he] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le_pow (m+1))
      (by norm_num))

private lemma one_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Set Ω) :
    μ.real s ≤ 1 := (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma cheb_le (d : ℕ) {u : ℝ} (hu : 1 < u) : cheb d u ≤ (2*u)^d := by
  have hs : Real.sqrt (u^2 - 1) ≤ u := Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
  have hp := Real.sqrt_nonneg (u^2 - 1)
  have h₁ := pow_le_pow_left₀ (show 0 ≤ u + Real.sqrt (u^2 - 1) by linarith)
    (show u + Real.sqrt (u^2 - 1) ≤ 2 * u by linarith) d
  have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr hs)
    (show u - Real.sqrt (u^2 - 1) ≤ 2 * u by linarith) d
  unfold cheb
  linarith

-- For p the mass below b and c > b, apply the dilation inequality at
-- u = 2t/p. The choice of scale absorbs the Chebyshev bound (2u)^d.
private lemma tail {f : Ω → ℝ} (hm : Measurable f) {d : ℕ} (hd : 0 < d)
    (hdil : Dilation μ f d) {b c : ℝ} (hb : 0 ≤ b) (hc : b < c)
    (p : ℝ) (hp : 0 < p) (he : p = μ.real {x | |f x| ≤ b}) (t : ℝ) (_ht : 0 < t) :
    μ.real {x | t ≤ p / 4 * (|f x| / c) ^ ((d:ℝ)⁻¹)} ≤ 2 * Real.exp (-t) := by
  have hp' : p ≤ 1 := he.trans_le (one_bound _ _)
  by_cases ht' : 2 * t ≤ p
  · exact (one_bound _ _).trans (by linarith [Real.add_one_le_exp (-t)])
  let u := 2 * t / p
  have hu : 1 < u := (one_lt_div hp).mpr (not_le.mp ht')
  have hc' := hb.trans_lt hc
  have hμ : μ.real {x | c ≤ |f x|} ≤ Real.exp (-p) := by
    have hx : {x | c ≤ |f x|} ⊆ {x | |f x| ≤ b}ᶜ :=
      fun _ hx => not_le.mpr (hc.trans_le hx)
    have h := measureReal_mono (μ := μ) hx
    rw [probReal_compl_eq_one_sub (measurableSet_le hm.abs measurable_const), ← he] at h
    linarith [Real.add_one_le_exp (-p)]
  refine le_trans (measureReal_mono ?_) ((hdil c u hc' hu).trans ?_)
  · intro x hx
    change t ≤ p / 4 * (|f x| / c) ^ ((d:ℝ)⁻¹) at hx
    have h : 2 * u ≤ (|f x| / c) ^ ((d:ℝ)⁻¹) := by
      unfold u
      rw [← mul_div_assoc, div_le_iff₀ hp]
      linarith
    have h' := pow_le_pow_left₀ (show 0 ≤ 2 * u by linarith) h d
    rw [Real.rpow_inv_natCast_pow (by positivity) hd.ne'] at h'
    rw [le_div_iff₀ hc'] at h'
    change c * cheb d u ≤ |f x|
    simpa only [mul_comm] using (mul_le_mul_of_nonneg_right (cheb_le d hu) hc'.le).trans h'
  · refine (Real.rpow_le_rpow measureReal_nonneg hμ (show 0 ≤ (u+1)/2 by linarith)).trans ?_
    rw [← Real.exp_mul]
    have heq : p*u = 2*t := mul_div_cancel₀ _ hp.ne'
    have hex := Real.exp_le_exp.mpr (show -p * ((u + 1) / 2) ≤ -t by linarith)
    linarith [Real.exp_pos (-t)]

-- The zero threshold follows from the same dilation estimate. Any open interval
-- of positive values with positive mass would contradict exponential decay if
-- the zero set carried an atom of mass p.
private lemma null_at_zero [TopologicalSpace Ω] [μ.IsOpenPosMeasure]
    {f : Ω → ℝ} (hm : Measurable f) (hf : Continuous f) {d : ℕ} (hd : 0 < d)
    (hdil : Dilation μ f d) {y : Ω} (hy : f y ≠ 0) :
    μ.real {x | |f x| ≤ 0} ≤ 0 := by
  by_contra! h
  let p := μ.real {x | |f x| ≤ 0}
  have hp : 0 < p := h
  let a := |f y| / 2
  have ha : 0 < a := half_pos (abs_pos.mpr hy)
  let q := μ.real {x | a < |f x|}
  have hq : 0 < q := by
    have hu : IsOpen {x | a < |f x|} := isOpen_lt continuous_const hf.abs
    exact ENNReal.toReal_pos
      (hu.measure_pos μ ⟨y, half_lt_self (abs_pos.mpr hy)⟩).ne' (measure_ne_top _ _)
  let t := 2 / q
  have ht : 0 < t := by unfold t; positivity
  let c := a / (4*t/p)^d
  have hc : 0 < c := by unfold c; positivity
  have hle : q ≤ 2 * Real.exp (-t) := by
    refine le_trans (measureReal_mono ?_) (tail hm hd hdil le_rfl hc p hp rfl t ht)
    intro x hx
    change a < |f x| at hx
    have hax : (4*t/p)^d ≤ |f x| / c := by
      rw [le_div_iff₀ hc]
      exact (mul_div_cancel₀ _ (by positivity)).trans_le hx.le
    have hroot := Real.rpow_le_rpow (by positivity) hax
      (show 0 ≤ (d:ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (by positivity) hd.ne', div_le_iff₀ hp] at hroot
    change t ≤ p / 4 * (|f x| / c) ^ ((d:ℝ)⁻¹)
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at hle
  have he : q * t = 2 := mul_div_cancel₀ _ hq.ne'
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) hq.le]

-- Set c = (4/3)εσ. The 2d-th moment controls the original second moment,
-- with 2(4/3)^2 ≤ 2^(2d) absorbing the extra factors before taking roots.
private lemma small_ball {f : Ω → ℝ} (hm : Measurable f) {d : ℕ} (hd : 0 < d)
    (hdil : Dilation μ f d) {σ : ℝ} (hs : 0 < σ) (hv : σ^2 ≤ ∫ x, f x ^ 2 ∂μ)
    (ε : ℝ) (hε : 0 < ε) :
    μ.real {x | |f x| ≤ ε * σ} ≤ 16 * d * ε ^ ((d:ℝ)⁻¹) := by
  let p := μ.real {x | |f x| ≤ ε * σ}
  change p ≤ _
  by_cases hp : 0 < p
  swap
  · exact (not_lt.mp hp).trans (by positivity)
  let c := (4 / 3 : ℝ) * ε * σ
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < ε * σ := mul_pos hε hs
  have hbc : ε * σ < c := by unfold c; linarith
  let z := fun x => p / 4 * (|f x| / c) ^ ((d:ℝ)⁻¹)
  have hn : 0 < d * 2 := Nat.mul_pos hd (by decide)
  have hz (x : Ω) : 0 ≤ z x := by unfold z; positivity
  have hmz : Measurable z := by
    unfold z
    exact measurable_const.mul ((hm.abs.div_const c).pow_const _)
  have hM := moments hz hmz (tail hm hd hdil hb.le hbc p hp rfl) _ hn
  have hid (x : Ω) : z x ^ (d * 2) * c^2 = (p / 4) ^ (d * 2) * f x ^ 2 := by
    unfold z
    rw [mul_pow, pow_mul ((|f x| / c) ^ ((d:ℝ)⁻¹)),
      Real.rpow_inv_natCast_pow (by positivity) hd.ne', div_pow (|f x|) c, mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ hc.ne'), sq_abs]
  have hbnd : (p / 4) ^ (d * 2) * σ ^ 2 ≤ 2 * (↑(d * 2) : ℝ) ^ (d * 2) * c ^ 2 := by
    calc
      _ ≤ (p / 4) ^ (d * 2) * ∫ x, f x ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left hv (by positivity)
      _ = (∫ x, z x ^ (d * 2) ∂μ) * c ^ 2 := by
        rw [← integral_const_mul, ← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun x => (hid x).symm)
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (sq_nonneg _)
  have hscale : (p / 4) ≤ (4 * d) * ε ^ ((d:ℝ)⁻¹) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn.ne').mp
    apply le_of_mul_le_mul_right _ (pow_pos hs 2)
    refine hbnd.trans ?_
    have hpow : (4:ℝ) ≤ 2 ^ (d * 2) := by
      have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 2 ≤ d * 2 by omega)
      norm_num at this
      exact this
    rw [mul_pow (4 * (d:ℝ)), pow_mul (ε ^ ((d:ℝ)⁻¹)),
      Real.rpow_inv_natCast_pow hε.le hd.ne']
    have h2 : 4 * (d:ℝ) = 2 * (↑(d * 2) : ℝ) := by push_cast; ring
    rw [h2, mul_pow 2 (↑(d * 2) : ℝ)]
    have hq : 2 * (4/3:ℝ)^2 ≤ 2 ^ (d * 2) := by linarith
    unfold c
    convert! mul_le_mul_of_nonneg_right hq
      (show 0 ≤ (↑(d * 2) : ℝ) ^ (d * 2) * ε ^ 2 * σ ^ 2 by positivity) using 1 <;> ring
  linarith

end
end OMA.S_mo_361148

open OMA.S_mo_361148 MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_361148.main := by
  intro h n hn m v hv P hP d hd₀ hle
  let : IsProbabilityMeasure (gaussian n m v) := by unfold gaussian; infer_instance
  intro f σ ε hε
  have hf : Continuous f := P.continuous_eval
  have hm := hf.measurable
  by_cases he : P.totalDegree = 0
  · have eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp he
    have hne : P.coeff 0 ≠ 0 := fun he' => hP (eq.trans (by rw [he', map_zero]))
    have hf' : f = fun _ => P.coeff 0 := by
      funext x
      unfold f
      conv_lhs => rw [eq, MvPolynomial.eval_C]
    have hs : σ = 0 := by unfold σ; rw [hf']; simp [variance, evariance]
    have hemp : {x | |f x| ≤ ε * σ} = ∅ := by
      simp [hs, hf', not_le.mpr (abs_pos.mpr hne)]
    rw [hemp, measureReal_empty]
    positivity
  have hd := Nat.pos_of_ne_zero he
  have hdil := h n hn m v hv P hd
  have hs : 0 ≤ σ := Real.sqrt_nonneg _
  by_cases hb : ε * σ = 0
  · rw [hb]
    have hy : ∃ y, f y ≠ 0 := by
      by_contra! hzero
      have he : P = 0 := MvPolynomial.funext fun x => by rw [map_zero]; exact hzero x
      exact hP he
    obtain ⟨y, hy⟩ := hy
    let : (gaussianReal m v).IsOpenPosMeasure :=
      (gaussianReal_absolutelyContinuous' m hv).isOpenPosMeasure
    let : (gaussian n m v).IsOpenPosMeasure := by unfold gaussian; infer_instance
    exact (null_at_zero hm hf hd hdil hy).trans (by positivity)
  have hε' : 0 < ε := hε.lt_of_ne (left_ne_zero_of_mul hb).symm
  have hs' : 0 < σ := hs.lt_of_ne (right_ne_zero_of_mul hb).symm
  by_cases heps : ε ≤ 1
  swap
  · refine (one_bound _ _).trans ?_
    exact one_le_mul_of_one_le_of_one_le
      (by
        have : (1:ℝ) ≤ d := by exact_mod_cast hd₀
        linarith)
      (Real.one_le_rpow (not_le.mp heps).le (by positivity))
  have hpow := Real.rpow_le_rpow_of_exponent_ge hε' heps
    (inv_anti₀ (show (0:ℝ) < P.totalDegree by positivity)
      (show (P.totalDegree:ℝ) ≤ d by exact_mod_cast hle))
  refine le_trans (small_ball hm hd hdil hs' ?_ ε hε') ?_
  swap
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by norm_num))
      hpow (by positivity) (by positivity)
  rw [show σ ^ 2 = variance f (gaussian n m v) from Real.sq_sqrt (variance_nonneg _ _)]
  exact variance_le_expectation_sq hm.aestronglyMeasurable
