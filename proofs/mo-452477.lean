import OMAStatements.S_mo_452477
import Mathlib

namespace OMA.S_mo_452477

open Set MeasureTheory Filter
open scoped ENNReal Topology

private noncomputable abbrev rising (a : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval a

private lemma rising_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < rising a n := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    change 0 < (ascPochhammer ℝ (n + 1)).eval a
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private lemma choose_eq_rising (a : ℝ) (n : ℕ) :
    Ring.choose (a + n - 1) n = rising a n / n.factorial := by
  rw [← Ring.multichoose_eq, eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero n)]
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  simpa [rising, nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval, mul_comm] using h

private def shape (t : ℝ) : ℝ := t * (1 - t)

private lemma shape_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < shape t :=
  mul_pos ht.1 (sub_pos.mpr ht.2)

private lemma shape_le (t : ℝ) : shape t ≤ 1 / 4 := by
  unfold shape
  nlinarith [sq_nonneg (t - 1 / 2)]

private lemma series_binomial {z : ℝ} (hz : 0 ≤ z) (h : z < 1) :
    HasSum (fun n : ℕ => rising (2 / 3) n / n.factorial * z ^ n)
      ((1 - z) ^ (-2 / 3 : ℝ)) := by
  have hz' : z ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_eq_enorm_sub, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hz]
      using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 h
  have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (2 / 3)).hasSum_sub hz'
  rw [show (-2 / 3 : ℝ) = -(2 / 3) by ring, Real.rpow_neg (by linarith), ← one_div]
  simpa only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq', choose_eq_rising,
    smul_eq_mul] using hs

private noncomputable def betaDiag (a : ℝ) : ℝ :=
  Real.Gamma a ^ 2 / Real.Gamma (a + a)

private lemma betaDiag_pos {a : ℝ} (ha : 0 < a) : 0 < betaDiag a := by
  unfold betaDiag
  positivity

/-- The diagonal Euler beta integral in real, nonnegative form. -/
private lemma lintegral_betaDiag {a : ℝ} (ha : 0 < a) :
    (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (shape t ^ (a - 1))) =
      ENNReal.ofReal (betaDiag a) := by
  let f : ℝ → ℝ := fun t => shape t ^ (a - 1)
  let g : ℝ → ℂ := fun t => (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((a : ℂ) - 1)
  have hfg : EqOn (fun t => (f t : ℂ)) g (Ioo (0 : ℝ) 1) := by
    intro t ht
    have ht₀ : 0 ≤ t := ht.1.le
    have ht₁ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    dsimp [f, g, shape]
    rw [Real.mul_rpow ht₀ ht₁, Complex.ofReal_mul, Complex.ofReal_cpow ht₀,
      Complex.ofReal_cpow ht₁]
    push_cast
    rfl
  have hg : IntegrableOn g (Ioo (0 : ℝ) 1) := by
    have h := Complex.betaIntegral_convergent
      (by simpa : 0 < (a : ℂ).re) (by simpa : 0 < (a : ℂ).re)
    have h' : IntegrableOn g (Ioc (0 : ℝ) 1) := by
      simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h.1
    exact h'.mono_set Ioo_subset_Ioc_self
  have hf : IntegrableOn f (Ioo (0 : ℝ) 1) := by
    have h := Complex.reCLM.integrable_comp hg
    refine h.congr (ae_restrict_iff' measurableSet_Ioo |>.2
      (Filter.Eventually.of_forall fun t ht => ?_))
    change (g t).re = f t
    rw [← hfg ht]
    exact Complex.ofReal_re _
  change (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (f t)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hf]
  · congr 1
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,
      setIntegral_congr_fun measurableSet_Ioo hfg,
      setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    change Complex.betaIntegral (a : ℂ) (a : ℂ) = (betaDiag a : ℂ)
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa)]
    simp [betaDiag, pow_two, ← Complex.ofReal_add, Complex.Gamma_ofReal]
  · exact ae_restrict_iff' measurableSet_Ioo |>.2
      (Filter.Eventually.of_forall fun t ht => Real.rpow_nonneg (shape_pos ht).le _)

private lemma betaDiag_succ {a : ℝ} (ha : 0 < a) :
    betaDiag (a + 1) = betaDiag a * (a / (4 * (a + 1 / 2))) := by
  have ha₂ : 0 < a + a := by positivity
  have ha₃ : 0 < a + a + 1 := by positivity
  unfold betaDiag
  rw [show a + 1 + (a + 1) = (a + a + 1) + 1 by ring,
    Real.Gamma_add_one ha₃.ne', Real.Gamma_add_one ha₂.ne', Real.Gamma_add_one ha.ne']
  field_simp [ha.ne', (Real.Gamma_pos_of_pos ha₂).ne',
    show a * 2 + 1 ≠ 0 by positivity, show a + a + 1 ≠ 0 from ha₃.ne',
    show a + a ≠ 0 from ha₂.ne', show a + 1 / 2 ≠ 0 by positivity]
  ring

private lemma betaDiag_nat (n : ℕ) :
    betaDiag ((n : ℝ) + 2 / 3) =
      betaDiag (2 / 3) * rising (2 / 3) n / (4 ^ n * rising (7 / 6) n) := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    have h₁ : 0 < rising (7 / 6) n := rising_pos (by norm_num) n
    have h₂ : 0 < (n : ℝ) + 7 / 6 := by positivity
    rw [Nat.cast_succ, show (n : ℝ) + 1 + 2 / 3 = (n + 2 / 3) + 1 by ring,
      betaDiag_succ (by positivity), ih]
    simp only [rising, ascPochhammer_succ_eval, pow_succ] at *
    field_simp [h₁.ne', h₂.ne', show (7 / 6 : ℝ) + n ≠ 0 by positivity,
      show (n : ℝ) + 2 / 3 + 1 / 2 ≠ 0 by positivity]
    ring

private noncomputable abbrev hypergeomTerm (z : ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ)⁻¹ * rising (2 / 3) n * rising (2 / 3) n *
    (rising (7 / 6) n)⁻¹) * z ^ n

private lemma hypergeomTerm_nonneg {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    0 ≤ hypergeomTerm z n := by
  have h₁ := rising_pos (by norm_num : (0 : ℝ) < 2 / 3) n
  have h₂ := rising_pos (by norm_num : (0 : ℝ) < 7 / 6) n
  unfold hypergeomTerm
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h₁.le) h₁.le)
    (inv_nonneg.mpr h₂.le)) (pow_nonneg hz _)

private lemma hypergeom_hasSum {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1) :
    HasSum (hypergeomTerm z) (areaHypergeom z) := by
  let p := ordinaryHypergeometricSeries ℝ (2 / 3 : ℝ) (2 / 3) (7 / 6)
  have hp : p.radius = 1 := by
    apply ordinaryHypergeometricSeries_radius_eq_one
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨by linarith, by linarith, by linarith⟩
  have hz : z ∈ Metric.eball (0 : ℝ) p.radius := by
    rw [hp]
    simpa [Metric.mem_eball, edist_eq_enorm_sub, ← ofReal_norm, Real.norm_eq_abs,
      abs_of_nonneg hz₀] using
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 hz₁
  simpa only [p, ordinaryHypergeometricSeries_apply_eq', smul_eq_mul, areaHypergeom,
    ordinaryHypergeometric, hypergeomTerm] using p.hasSum hz

private lemma hypergeom_nonneg {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1) :
    0 ≤ areaHypergeom z := by
  rw [← (hypergeom_hasSum hz₀ hz₁).tsum_eq]
  exact tsum_nonneg (hypergeomTerm_nonneg hz₀)

/-- Expand the binomial factor and integrate the nonnegative series term by term. -/
private lemma lintegral_hypergeom {k : ℝ} (hk₀ : 0 < k) (hk₄ : k < 4) :
    (∫⁻ t in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (shape t ^ (-1 / 3 : ℝ) * (1 - k * shape t) ^ (-2 / 3 : ℝ))) =
      ENNReal.ofReal (betaDiag (2 / 3) * areaHypergeom (k / 4)) := by
  let coeff : ℕ → ℝ := fun n => rising (2 / 3) n / n.factorial * k ^ n
  let term : ℕ → ℝ → ℝ := fun n t => coeff n * shape t ^ ((n : ℝ) + 2 / 3 - 1)
  have hcoeff (n : ℕ) : 0 ≤ coeff n := by
    exact mul_nonneg (div_nonneg (rising_pos (by norm_num) n).le (by positivity))
      (pow_nonneg hk₀.le n)
  have hterm : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ n, 0 ≤ term n t := by
    intro t ht n
    exact mul_nonneg (hcoeff n) (Real.rpow_nonneg (shape_pos ht).le _)
  have hsum : ∀ t ∈ Ioo (0 : ℝ) 1, HasSum (fun n => term n t)
      (shape t ^ (-1 / 3 : ℝ) * (1 - k * shape t) ^ (-2 / 3 : ℝ)) := by
    intro t ht
    have hq := shape_pos ht
    have hz : k * shape t < 1 := by nlinarith [mul_le_mul_of_nonneg_left (shape_le t) hk₀.le]
    have heq : (fun n => term n t) =
        (fun n : ℕ => shape t ^ (-1 / 3 : ℝ) *
          (rising (2 / 3) n / n.factorial * (k * shape t) ^ n)) := by
      funext n
      dsimp [term, coeff]
      rw [show (n : ℝ) + 2 / 3 - 1 = (n : ℝ) + (-1 / 3) by ring,
        Real.rpow_add hq, Real.rpow_natCast, mul_pow]
      ring
    rw [heq]
    exact (series_binomial (mul_nonneg hk₀.le hq.le) hz).mul_left _
  have hmeas (n : ℕ) : Measurable (fun t => ENNReal.ofReal (term n t)) := by
    unfold term shape
    fun_prop
  calc
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ∑' n, ENNReal.ofReal (term n t) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      dsimp only
      rw [← ENNReal.ofReal_tsum_of_nonneg (hterm t ht) (hsum t ht).summable,
        (hsum t ht).tsum_eq]
    _ = ∑' n, ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (term n t) :=
      lintegral_tsum fun n => (hmeas n).aemeasurable
    _ = ∑' n, ENNReal.ofReal (betaDiag (2 / 3) * hypergeomTerm (k / 4) n) := by
      apply tsum_congr
      intro n
      have ha : 0 < (n : ℝ) + 2 / 3 := by positivity
      simp only [term, ENNReal.ofReal_mul (hcoeff n)]
      rw [lintegral_const_mul _ (by unfold shape; fun_prop), lintegral_betaDiag ha,
        ← ENNReal.ofReal_mul (hcoeff n), betaDiag_nat]
      congr 1
      simp only [coeff, hypergeomTerm, div_eq_mul_inv, mul_pow]
      ring_nf
      simp only [one_div]
    _ = _ := by
      have hz₀ : 0 ≤ k / 4 := by positivity
      have hz₁ : k / 4 < 1 := by linarith
      have hγ : 0 < betaDiag (2 / 3) := betaDiag_pos (by norm_num)
      have h := (hypergeom_hasSum hz₀ hz₁).mul_left (betaDiag (2 / 3))
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg hγ.le (hypergeomTerm_nonneg hz₀ n)) h.summable, h.tsum_eq]


private lemma det_pair (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    T.det = (T (1, 0)).1 * (T (0, 1)).2 - (T (0, 1)).1 * (T (1, 0)).2 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr]

private def sectorParam (e f : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (e * (p.1 * p.2), f * ((1 - p.1) * p.2))

private noncomputable def sectorDerivative (e f : ℝ) (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (e • (p.1 • y + p.2 • x)).prod (f • ((1 - p.1) • y + p.2 • (-x)))

private lemma hasFDerivAt_sector (e f : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (sectorParam e f) (sectorDerivative e f p) p := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have h1 := (hx.mul hy).const_mul e
  have h2 := (((hasFDerivAt_const (1 : ℝ) p).sub hx).mul hy).const_mul f
  change HasFDerivAt (fun x : ℝ × ℝ => (e * (x.1 * x.2), f * ((1 - x.1) * x.2))) _ p
  simpa only [sectorDerivative, zero_sub, Pi.sub_apply, Pi.mul_apply] using h1.prodMk h2

private lemma sector_det (e f : ℝ) (p : ℝ × ℝ) :
    (sectorDerivative e f p).det = e * f * p.2 := by
  change (sectorDerivative e f p).toLinearMap.det = _
  rw [det_pair]
  simp [sectorDerivative]
  ring

private lemma sign_abs {e : ℝ} (he : e ^ 2 = 1) : |e| = 1 := by
  have h : e = 1 ∨ e = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using he)
  rcases h with rfl | rfl <;> norm_num

private lemma sign_mul_sign {e u : ℝ} (he : e ^ 2 = 1) : e * (e * u) = u := by
  rw [← mul_assoc, ← pow_two, he, one_mul]

private def normalizedRegion (ρ D : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1 * p.2| * (p.1 ^ 2 + 2 * ρ * p.1 * p.2 + p.2 ^ 2) ^ 2 ≤ D}

private def signedQuadrant (e f : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < e * p.1 ∧ 0 < f * p.2}

private def radialDomain (k D : ℝ) : Set (ℝ × ℝ) :=
  (Ioo 0 1 ×ˢ Ioi 0) ∩ {p | p.2 ^ 6 * (shape p.1 * (1 - k * shape p.1) ^ 2) ≤ D}

private lemma measurableSet_radialDomain (k D : ℝ) : MeasurableSet (radialDomain k D) := by
  refine (measurableSet_Ioo.prod measurableSet_Ioi).inter (measurableSet_le ?_ measurable_const)
  unfold shape
  fun_prop

private lemma sector_param_coordinates {e f : ℝ} (he : e ^ 2 = 1) (hf : f ^ 2 = 1)
    (p : ℝ × ℝ) :
    e * (sectorParam e f p).1 = p.1 * p.2 ∧
    f * (sectorParam e f p).2 = (1 - p.1) * p.2 :=
  ⟨sign_mul_sign he, sign_mul_sign hf⟩

private lemma sector_injective {e f k D : ℝ} (he : e ^ 2 = 1) (hf : f ^ 2 = 1) :
    InjOn (sectorParam e f) (radialDomain k D) := by
  intro p hp q hq h
  have h₁ := (sector_param_coordinates he hf p).1.symm.trans
    ((congrArg (fun r : ℝ × ℝ => e * r.1) h).trans (sector_param_coordinates he hf q).1)
  have h₂ := (sector_param_coordinates he hf p).2.symm.trans
    ((congrArg (fun r : ℝ × ℝ => f * r.2) h).trans (sector_param_coordinates he hf q).2)
  have hs : p.2 = q.2 := by linarith [h₁, h₂]
  exact Prod.ext (mul_right_cancel₀ hp.1.2.ne' (hs ▸ h₁)) hs

private lemma sector_param_mem {e f ρ D : ℝ} (he : e ^ 2 = 1) (hf : f ^ 2 = 1)
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi 0) :
    sectorParam e f p ∈ signedQuadrant e f ∩ normalizedRegion ρ D ↔
      p ∈ radialDomain (2 * (1 - e * f * ρ)) D := by
  have ht : p.1 ∈ Ioo (0 : ℝ) 1 := hp.1
  have hs : 0 < p.2 := hp.2
  have hy := sub_pos.mpr ht.2
  obtain ⟨hx₁, hx₂⟩ := sector_param_coordinates he hf p
  have hquad : sectorParam e f p ∈ signedQuadrant e f := by
    change 0 < e * (sectorParam e f p).1 ∧ 0 < f * (sectorParam e f p).2
    rw [hx₁, hx₂]
    exact ⟨mul_pos ht.1 hs, mul_pos hy hs⟩
  have habs : |(sectorParam e f p).1 * (sectorParam e f p).2| =
      p.2 ^ 2 * shape p.1 := by
    simp only [sectorParam, abs_mul, sign_abs he, sign_abs hf, one_mul,
      abs_of_pos ht.1, abs_of_pos hs, abs_of_pos hy, shape]
    ring
  have hpoly : (sectorParam e f p).1 ^ 2 + 2 * ρ * (sectorParam e f p).1 *
      (sectorParam e f p).2 + (sectorParam e f p).2 ^ 2 =
      p.2 ^ 2 * (1 - 2 * (1 - e * f * ρ) * shape p.1) := by
    simp only [sectorParam, mul_pow, he, hf, one_mul, shape]
    ring
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [and_iff_right hquad, and_iff_right hp]
  change |(sectorParam e f p).1 * (sectorParam e f p).2| *
      ((sectorParam e f p).1 ^ 2 + 2 * ρ * (sectorParam e f p).1 *
        (sectorParam e f p).2 + (sectorParam e f p).2 ^ 2) ^ 2 ≤ D ↔ _
  rw [habs, hpoly]
  simp only [mem_ofPred_eq]
  ring_nf

/-- A signed quadrant is parametrized by the total radius and the fraction in its first coordinate. -/
private lemma sector_image {e f ρ D : ℝ} (he : e ^ 2 = 1) (hf : f ^ 2 = 1) :
    sectorParam e f '' radialDomain (2 * (1 - e * f * ρ)) D =
      signedQuadrant e f ∩ normalizedRegion ρ D := by
  ext p
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact (sector_param_mem he hf hr.1).2 hr
  · intro hp
    have hx : 0 < e * p.1 := hp.1.1
    have hy : 0 < f * p.2 := hp.1.2
    let s := e * p.1 + f * p.2
    let t := (e * p.1) / s
    have hs : 0 < s := add_pos hx hy
    have ht : t ∈ Ioo (0 : ℝ) 1 := by
      exact ⟨div_pos hx hs, (div_lt_one hs).2 (lt_add_of_pos_right _ hy)⟩
    have h₁ : t * s = e * p.1 := div_mul_cancel₀ _ hs.ne'
    have h₂ : (1 - t) * s = f * p.2 := by
      rw [sub_mul, one_mul, h₁]
      exact add_sub_cancel_left _ _
    have hparam : sectorParam e f (t, s) = p := by
      apply Prod.ext
      · change e * (t * s) = p.1
        rw [h₁, sign_mul_sign he]
      · change f * ((1 - t) * s) = p.2
        rw [h₂, sign_mul_sign hf]
    have hd : (t, s) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi 0 := ⟨ht, hs⟩
    exact ⟨(t, s), (sector_param_mem he hf hd).1 (hparam ▸ hp), hparam⟩

private lemma lintegral_radial {R : ℝ} (hR : 0 < R) :
    (∫⁻ r in Ioc (0 : ℝ) R, ENNReal.ofReal r) = ENNReal.ofReal (R ^ 2 / 2) := by
  have h : IntervalIntegrable (fun r : ℝ => r) volume 0 R :=
    continuous_id.intervalIntegrable ..
  have hi : IntegrableOn (fun r : ℝ => r) (Ioc 0 R) volume := by
    simpa only [uIoc_of_le hR.le] using h.1
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc 0 R)] (fun r : ℝ => r) :=
    ae_restrict_iff' measurableSet_Ioc |>.2
      (Filter.Eventually.of_forall fun _ ht => ht.1.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← intervalIntegral.integral_of_le hR.le, integral_id]
  norm_num

/-- Tonelli reduces the radial integral to sections of the form `Ioc 0 R`. -/
private lemma lintegral_radialDomain {k D : ℝ} (hk₀ : 0 < k) (hk₄ : k < 4) (hD : 0 < D) :
    (∫⁻ p in radialDomain k D, ENNReal.ofReal p.2) =
      ENNReal.ofReal (D ^ (1 / 3 : ℝ) / 2) *
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (shape t ^ (-1 / 3 : ℝ) * (1 - k * shape t) ^ (-2 / 3 : ℝ)) := by
  let test : Set (ℝ × ℝ) :=
    {p | p.2 ^ 6 * (shape p.1 * (1 - k * shape p.1) ^ 2) ≤ D}
  have htest : MeasurableSet test := by
    apply measurableSet_le _ measurable_const
    unfold shape
    fun_prop
  change (∫⁻ p in (Ioo 0 1 ×ˢ Ioi 0) ∩ test, ENNReal.ofReal p.2) = _
  rw [Set.inter_comm, ← Measure.restrict_restrict htest, ← lintegral_indicator htest]
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  rw [← lintegral_const_mul _ (by unfold shape; fun_prop)]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  let A := shape t * (1 - k * shape t) ^ 2
  have hq := shape_pos ht
  have hb : 0 < 1 - k * shape t := by
    nlinarith [mul_le_mul_of_nonneg_left (shape_le t) hk₀.le]
  have ha : 0 < A := mul_pos hq (sq_pos_of_pos hb)
  let R := (D / A) ^ (1 / 6 : ℝ)
  have hratio : 0 < D / A := div_pos hD ha
  have hR : 0 < R := Real.rpow_pos_of_pos hratio _
  have hR6 : R ^ 6 = D / A := by
    dsimp [R]
    rw [← Real.rpow_mul_natCast hratio.le]
    norm_num
  have hs (r : ℝ) (hr : 0 < r) : (t, r) ∈ test ↔ r ≤ R := by
    change r ^ 6 * A ≤ D ↔ _
    rw [← le_div_iff₀ ha, ← hR6]
    exact pow_le_pow_iff_left₀ hr.le hR.le (by norm_num)
  have hEq : EqOn (fun r => test.indicator (fun p => ENNReal.ofReal p.2) (t, r))
      ((Iic R).indicator ENNReal.ofReal) (Ioi 0) := by
    intro r hr
    by_cases hr' : r ≤ R
    · simp [Set.indicator_of_mem, (hs r hr).2 hr', hr']
    · simp [Set.indicator_of_notMem, (hs r hr).not.mpr hr', hr']
  dsimp only
  rw [setLIntegral_congr_fun measurableSet_Ioi hEq,
    lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  rw [inter_comm, show Ioi (0 : ℝ) ∩ Iic R = Ioc 0 R from rfl, lintegral_radial hR]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ D ^ (1 / 3 : ℝ) / 2)]
  congr 1
  have hRsq : R ^ 2 = D ^ (1 / 3 : ℝ) *
      (shape t ^ (-1 / 3 : ℝ) * (1 - k * shape t) ^ (-2 / 3 : ℝ)) := by
    dsimp [R]
    rw [← Real.rpow_mul_natCast hratio.le, show (1 / 6 : ℝ) * (2 : ℕ) = 1 / 3 by norm_num,
      Real.div_rpow hD.le ha.le, div_eq_mul_inv]
    congr 1
    rw [← Real.rpow_neg ha.le]
    dsimp [A]
    rw [Real.mul_rpow hq.le (sq_nonneg _), ← Real.rpow_natCast_mul hb.le]
    ring_nf
  rw [hRsq]
  ring

private lemma quadrant_area {e f ρ D : ℝ} (he : e ^ 2 = 1) (hf : f ^ 2 = 1)
    (hk₀ : 0 < 2 * (1 - e * f * ρ)) (hk₄ : 2 * (1 - e * f * ρ) < 4) (hD : 0 < D) :
    volume (signedQuadrant e f ∩ normalizedRegion ρ D) =
      ENNReal.ofReal (D ^ (1 / 3 : ℝ) / 2 *
        (betaDiag (2 / 3) * areaHypergeom ((2 * (1 - e * f * ρ)) / 4))) := by
  rw [← sector_image he hf, ← lintegral_abs_det_fderiv_eq_addHaar_image volume
    (measurableSet_radialDomain _ _) (fun p _ => (hasFDerivAt_sector e f p).hasFDerivWithinAt)
    (sector_injective he hf)]
  calc
    _ = ∫⁻ p in radialDomain (2 * (1 - e * f * ρ)) D, ENNReal.ofReal p.2 := by
      apply setLIntegral_congr_fun (measurableSet_radialDomain _ _)
      intro p hp
      have hp₂ : 0 < p.2 := hp.1.2
      simp [sector_det, abs_mul, sign_abs he, sign_abs hf, abs_of_pos hp₂]
    _ = _ := by
      rw [lintegral_radialDomain hk₀ hk₄ hD, lintegral_hypergeom hk₀ hk₄,
        ← ENNReal.ofReal_mul (by positivity)]

private lemma volume_split_sign {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) (hzero : volume (g ⁻¹' {0}) = 0) :
    volume s = volume (g ⁻¹' Ioi 0 ∩ s) + volume (g ⁻¹' Iio 0 ∩ s) := by
  have heq : s \ (g ⁻¹' {0}) = (g ⁻¹' Ioi 0 ∩ s) ∪ (g ⁻¹' Iio 0 ∩ s) := by
    ext p
    simp only [Set.mem_sdiff, mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff,
      mem_Ioi, mem_Iio]
    rcases lt_trichotomy (g p) 0 with h | h | h
    · simp [h, not_lt_of_ge h.le, h.ne]
    · simp [h]
    · simp [h, not_lt_of_ge h.le, h.ne']
  have hdis : Disjoint (g ⁻¹' Ioi 0 ∩ s) (g ⁻¹' Iio 0 ∩ s) := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hp'
    exact (not_lt_of_ge (show 0 < g p from hp.1).le) (show g p < 0 from hp'.1)
  rw [← measure_sdiff_null (s := s) hzero, heq,
    measure_union hdis ((hg measurableSet_Iio).inter hs)]

private lemma fst_axis_zero : volume ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {0}) = 0 := by
  have h : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {0} = ({0} : Set ℝ) ×ˢ univ := by
    ext p
    simp
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

private lemma snd_axis_zero : volume ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' {0}) = 0 := by
  have h : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' {0} = univ ×ˢ ({0} : Set ℝ) := by
    ext p
    simp
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]

private lemma normalized_area {ρ D : ℝ} (hLower : -1 < ρ) (hUpper : ρ < 1) (hD : 0 < D) :
    volume (normalizedRegion ρ D) =
      ENNReal.ofReal (D ^ (1 / 3 : ℝ) * betaDiag (2 / 3) *
        (areaHypergeom ((1 - ρ) / 2) + areaHypergeom ((1 + ρ) / 2))) := by
  let S := normalizedRegion ρ D
  have hS : MeasurableSet S := by
    exact measurableSet_le (by fun_prop) measurable_const
  have hsPos : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Ioi 0 ∩ S) :=
    (measurable_fst measurableSet_Ioi).inter hS
  have hsNeg : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Iio 0 ∩ S) :=
    (measurable_fst measurableSet_Iio).inter hS
  have hsum : volume S =
      (volume (signedQuadrant 1 1 ∩ S) + volume (signedQuadrant 1 (-1) ∩ S)) +
      (volume (signedQuadrant (-1) 1 ∩ S) + volume (signedQuadrant (-1) (-1) ∩ S)) := by
    rw [volume_split_sign hS measurable_fst fst_axis_zero,
      volume_split_sign hsPos measurable_snd snd_axis_zero,
      volume_split_sign hsNeg measurable_snd snd_axis_zero]
    have heq (e f : ℝ) :
        signedQuadrant e f ∩ S = {p : ℝ × ℝ | 0 < f * p.2} ∩ ({p | 0 < e * p.1} ∩ S) := by
      ext p
      simp only [signedQuadrant, mem_inter_iff, mem_ofPred_eq]
      tauto
    simp only [heq, one_mul, neg_one_mul, neg_pos, Set.preimage, mem_Ioi, mem_Iio]
  let P := D ^ (1 / 3 : ℝ) / 2 * (betaDiag (2 / 3) * areaHypergeom ((1 - ρ) / 2))
  let N := D ^ (1 / 3 : ℝ) / 2 * (betaDiag (2 / 3) * areaHypergeom ((1 + ρ) / 2))
  have hsame {e f : ℝ} (he : e ^ 2 = 1) (hf : f ^ 2 = 1) (hef : e * f = 1) :
      volume (signedQuadrant e f ∩ S) = ENNReal.ofReal P := by
    have hk₀ : 0 < 2 * (1 - e * f * ρ) := by rw [hef, one_mul]; linarith
    have hk₄ : 2 * (1 - e * f * ρ) < 4 := by rw [hef, one_mul]; linarith
    simpa only [S, P, hef, one_mul, show 2 * (1 - ρ) / 4 = (1 - ρ) / 2 by ring]
      using quadrant_area he hf hk₀ hk₄ hD
  have hopp {e f : ℝ} (he : e ^ 2 = 1) (hf : f ^ 2 = 1) (hef : e * f = -1) :
      volume (signedQuadrant e f ∩ S) = ENNReal.ofReal N := by
    have hk₀ : 0 < 2 * (1 - e * f * ρ) := by rw [hef, neg_one_mul]; linarith
    have hk₄ : 2 * (1 - e * f * ρ) < 4 := by rw [hef, neg_one_mul]; linarith
    simpa only [S, N, hef, show 2 * (1 - (-1) * ρ) / 4 = (1 + ρ) / 2 by ring]
      using quadrant_area he hf hk₀ hk₄ hD
  have hP : 0 ≤ P := by
    have h := hypergeom_nonneg (z := (1 - ρ) / 2) (by linarith) (by linarith)
    have hb := (betaDiag_pos (a := 2 / 3) (by norm_num)).le
    dsimp [P]
    exact mul_nonneg (by positivity) (mul_nonneg hb h)
  have hN : 0 ≤ N := by
    have h := hypergeom_nonneg (z := (1 + ρ) / 2) (by linarith) (by linarith)
    have hb := (betaDiag_pos (a := 2 / 3) (by norm_num)).le
    dsimp [N]
    exact mul_nonneg (by positivity) (mul_nonneg hb h)
  change volume S = _
  rw [hsum, hsame (e := 1) (f := 1) (by norm_num) (by norm_num) (by norm_num),
    hsame (e := -1) (f := -1) (by norm_num) (by norm_num) (by norm_num),
    hopp (e := 1) (f := -1) (by norm_num) (by norm_num) (by norm_num),
    hopp (e := -1) (f := 1) (by norm_num) (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add hP hN, ← ENNReal.ofReal_add hN hP,
    ← ENNReal.ofReal_add (add_nonneg hP hN) (add_nonneg hN hP)]
  congr 1
  dsimp [P, N]
  ring

private def coefficientRegion (a b c : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1 * p.2 * (a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2) ^ 2| ≤ 1}

/-- Normalize the two diagonal coefficients by scaling the coordinate axes. -/
private lemma coefficient_area {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) :
    let D := Real.sqrt a * Real.sqrt c
    let ρ := b / D
    volume (coefficientRegion a b c) =
      ENNReal.ofReal (D ^ (-2 / 3 : ℝ) * betaDiag (2 / 3) *
        (areaHypergeom ((1 - ρ) / 2) + areaHypergeom ((1 + ρ) / 2))) := by
  let A := Real.sqrt a
  let C := Real.sqrt c
  let D := A * C
  let ρ := b / D
  change volume (coefficientRegion a b c) =
    ENNReal.ofReal (D ^ (-2 / 3 : ℝ) * betaDiag (2 / 3) *
      (areaHypergeom ((1 - ρ) / 2) + areaHypergeom ((1 + ρ) / 2)))
  have hA : 0 < A := Real.sqrt_pos_of_pos ha
  have hC : 0 < C := Real.sqrt_pos_of_pos hc
  have hA₂ : A ^ 2 = a := Real.sq_sqrt ha.le
  have hC₂ : C ^ 2 = c := Real.sq_sqrt hc.le
  have hD : 0 < D := mul_pos hA hC
  have hD₂ : D ^ 2 = a * c := by
    dsimp [D]
    rw [mul_pow, hA₂, hC₂]
  have hρ : |ρ| < 1 := by
    dsimp [ρ]
    rw [abs_div, abs_of_pos hD, div_lt_one hD]
    exact (abs_of_pos hD) ▸ sq_lt_sq.mp (hD₂ ▸ hb)
  have hLower := (abs_lt.mp hρ).1
  have hUpper := (abs_lt.mp hρ).2
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![A⁻¹, 0; 0, C⁻¹]
  have hT (p : ℝ × ℝ) : T p = (p.1 / A, p.2 / C) := by
    simp [T, div_eq_mul_inv, mul_comm]
  have hdet : |T.det| = 1 / D := by
    rw [det_pair, hT, hT]
    simp [D, one_div, mul_comm, abs_of_pos hA, abs_of_pos hC, abs_mul]
  have hmem (p : ℝ × ℝ) : T p ∈ coefficientRegion a b c ↔ p ∈ normalizedRegion ρ D := by
    have hQ : a * (p.1 / A) ^ 2 + 2 * b * (p.1 / A) * (p.2 / C) + c * (p.2 / C) ^ 2 =
        p.1 ^ 2 + 2 * ρ * p.1 * p.2 + p.2 ^ 2 := by
      rw [← hA₂, ← hC₂]
      dsimp [ρ, D]
      field_simp [hA.ne', hC.ne']
    have hxy : |p.1 / A * (p.2 / C)| = |p.1 * p.2| / D := by
      rw [div_mul_div_comm, abs_div, abs_of_pos hD]
    rw [hT]
    change |p.1 / A * (p.2 / C) *
        (a * (p.1 / A) ^ 2 + 2 * b * (p.1 / A) * (p.2 / C) + c * (p.2 / C) ^ 2) ^ 2| ≤ 1 ↔ _
    have hsq : |(p.1 ^ 2 + 2 * ρ * p.1 * p.2 + p.2 ^ 2) ^ 2| =
        (p.1 ^ 2 + 2 * ρ * p.1 * p.2 + p.2 ^ 2) ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [hQ, abs_mul, hsq, hxy, div_mul_eq_mul_div, div_le_one hD]
    exact Iff.rfl
  have himage : T '' normalizedRegion ρ D = coefficientRegion a b c := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (hmem q).2 hq
    · intro hp
      let q : ℝ × ℝ := (p.1 * A, p.2 * C)
      have heq : T q = p := by
        rw [hT]
        exact Prod.ext (mul_div_cancel_right₀ _ hA.ne') (mul_div_cancel_right₀ _ hC.ne')
      exact ⟨q, (hmem q).1 (heq ▸ hp), heq⟩
  rw [← himage, Measure.addHaar_image_linearMap volume, hdet, normalized_area hLower hUpper hD,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show (-2 / 3 : ℝ) = 1 / 3 - 1 by ring, Real.rpow_sub hD, Real.rpow_one]
  ring

private lemma quadratic_coefficients (Q : QuadraticForm ℝ (ℝ × ℝ)) (p : ℝ × ℝ) :
    Q p = Q (1, 0) * p.1 ^ 2 +
      2 * ((Q (1, 1) - Q (1, 0) - Q (0, 1)) / 2) * p.1 * p.2 + Q (0, 1) * p.2 ^ 2 := by
  let u : ℝ × ℝ := (1, 0)
  let v : ℝ × ℝ := (0, 1)
  have hp : p.1 • u + p.2 • v = p := by
    ext <;> simp [u, v]
  have huv : u + v = (1, 1) := by
    norm_num [u, v, Prod.mk_add_mk]
  have hadd : Q (p.1 • u + p.2 • v) =
      QuadraticMap.polar Q (p.1 • u) (p.2 • v) + Q (p.1 • u) + Q (p.2 • v) := by
    simp [QuadraticMap.polar]
    ring
  rw [hp] at hadd
  rw [hadd, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
    Q.map_smul, Q.map_smul, QuadraticMap.polar, huv]
  change p.1 * (p.2 * (Q (1, 1) - Q (1, 0) - Q (0, 1))) +
    p.1 * p.1 * Q (1, 0) + p.2 * p.2 * Q (0, 1) = _
  ring

private lemma positive_coefficients {Q : QuadraticForm ℝ (ℝ × ℝ)} (hQ : Q.PosDef) :
    let a := Q (1, 0)
    let c := Q (0, 1)
    let b := (Q (1, 1) - a - c) / 2
    0 < a ∧ 0 < c ∧ b ^ 2 < a * c := by
  let a := Q (1, 0)
  let c := Q (0, 1)
  let b := (Q (1, 1) - a - c) / 2
  change 0 < a ∧ 0 < c ∧ b ^ 2 < a * c
  have ha : 0 < a := hQ _ (by simp)
  have hc : 0 < c := hQ _ (by simp)
  have htest : 0 < Q (-b / a, 1) := hQ _ (by simp)
  rw [quadratic_coefficients] at htest
  change 0 < a * (-b / a) ^ 2 + 2 * b * (-b / a) * 1 + c * (1 : ℝ) ^ 2 at htest
  have heq : a * (-b / a) ^ 2 + 2 * b * (-b / a) * 1 + c * (1 : ℝ) ^ 2 =
      c - b ^ 2 / a := by
    field_simp [ha.ne']
    ring
  rw [heq, sub_pos, div_lt_iff₀ ha] at htest
  exact ⟨ha, hc, by simpa [mul_comm] using htest⟩

private lemma general_area (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ))
    (F : QuadraticForm ℝ (ℝ × ℝ)) (hF : F.PosDef) :
    let a := F (L.symm (1, 0))
    let c := F (L.symm (0, 1))
    let b := (F (L.symm (1, 1)) - a - c) / 2
    let D := Real.sqrt a * Real.sqrt c
    let ρ := b / D
    volume {p : ℝ × ℝ | |(L p).1 * (L p).2 * (F p) ^ 2| ≤ 1} =
      ENNReal.ofReal (|(L.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).det| *
        D ^ (-2 / 3 : ℝ) * (Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3)) *
        (areaHypergeom ((1 - ρ) / 2) + areaHypergeom ((1 + ρ) / 2))) := by
  let Q := F.comp L.symm.toLinearMap
  let a := Q (1, 0)
  let c := Q (0, 1)
  let b := (Q (1, 1) - a - c) / 2
  have hQ : Q.PosDef := by
    intro p hp
    exact hF (L.symm p) (by simpa using hp)
  obtain ⟨ha, hc, hb⟩ : 0 < a ∧ 0 < c ∧ b ^ 2 < a * c := positive_coefficients hQ
  have hreg : L.symm '' coefficientRegion a b c =
      {p : ℝ × ℝ | |(L p).1 * (L p).2 * (F p) ^ 2| ≤ 1} := by
    rw [L.symm.image_eq_preimage_symm]
    ext p
    have h := quadratic_coefficients Q (L p)
    change F (L.symm (L p)) = _ at h
    rw [L.symm_apply_apply] at h
    change |(L p).1 * (L p).2 * (a * (L p).1 ^ 2 +
      2 * b * (L p).1 * (L p).2 + c * (L p).2 ^ 2) ^ 2| ≤ 1 ↔ _
    exact h ▸ Iff.rfl
  let D := Real.sqrt a * Real.sqrt c
  let ρ := b / D
  change volume _ = ENNReal.ofReal (|L.symm.toLinearMap.det| * D ^ (-2 / 3 : ℝ) *
    (Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3)) *
    (areaHypergeom ((1 - ρ) / 2) + areaHypergeom ((1 + ρ) / 2)))
  rw [← hreg]
  change volume (L.symm.toLinearMap '' coefficientRegion a b c) = _
  rw [Measure.addHaar_image_linearMap volume, coefficient_area ha hc hb,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [betaDiag, show (2 / 3 : ℝ) + 2 / 3 = 4 / 3 by norm_num]
  ring

private noncomputable def exampleInverse : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.2 - 7 * p.1, p.1)
  invFun p := (p.2, p.1 + 7 * p.2)
  left_inv p := by ext <;> first | rfl | (dsimp; ring)
  right_inv p := by ext <;> first | rfl | (dsimp; ring)
  map_add' p q := by ext <;> first | rfl | (dsimp; ring)
  map_smul' r p := by ext <;> first | rfl | (simp; ring)

private lemma example_area :
    volume {p : ℝ × ℝ | |p.2 * (p.1 + 7 * p.2) *
        (p.1 ^ 2 + p.1 * p.2 + 7 * p.2 ^ 2) ^ 2| ≤ 1} =
      ENNReal.ofReal ((7 : ℝ) ^ (-2 / 3 : ℝ) *
        (Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3)) *
        (areaHypergeom (27 / 28) + areaHypergeom (1 / 28))) := by
  have hreg : exampleInverse '' coefficientRegion 49 (-13 / 2) 1 =
      {p : ℝ × ℝ | |p.2 * (p.1 + 7 * p.2) *
        (p.1 ^ 2 + p.1 * p.2 + 7 * p.2 ^ 2) ^ 2| ≤ 1} := by
    rw [exampleInverse.image_eq_preimage_symm]
    ext p
    change |p.2 * (p.1 + 7 * p.2) *
      (49 * p.2 ^ 2 + 2 * (-13 / 2) * p.2 * (p.1 + 7 * p.2) +
        1 * (p.1 + 7 * p.2) ^ 2) ^ 2| ≤ 1 ↔ _
    have heq : 49 * p.2 ^ 2 + 2 * (-13 / 2) * p.2 * (p.1 + 7 * p.2) +
        1 * (p.1 + 7 * p.2) ^ 2 = p.1 ^ 2 + p.1 * p.2 + 7 * p.2 ^ 2 := by ring
    rw [heq]
    rfl
  have hdet : |exampleInverse.toLinearMap.det| = 1 := by
    rw [det_pair]
    change |(0 - 7 * 1 : ℝ) * 0 - (1 - 7 * 0) * 1| = 1
    norm_num
  rw [← hreg]
  change volume (exampleInverse.toLinearMap '' coefficientRegion 49 (-13 / 2) 1) = _
  rw [Measure.addHaar_image_linearMap volume, hdet, ENNReal.ofReal_one, one_mul,
    coefficient_area (by norm_num) (by norm_num) (by norm_num)]
  have h49 : Real.sqrt 49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h49, betaDiag]

end OMA.S_mo_452477

open OMA.S_mo_452477 in
theorem OMA.solution : type_of% @OMA.S_mo_452477.main := by
  constructor
  · intro L₁ L₂ F hL hF
    exact general_area (LinearEquiv.ofBijective (L₁.prod L₂) hL) F hF
  · exact example_area
