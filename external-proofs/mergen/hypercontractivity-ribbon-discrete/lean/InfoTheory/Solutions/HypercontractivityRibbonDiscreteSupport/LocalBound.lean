import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter Set
open scoped Topology

namespace InfoTheory.HypercontractivityRibbonDiscreteSupport

/-- Moment of a mean-one vector with one exceptional entry and weight `w` on the rest. -/
noncomputable def oneOutlierMoment (w r k t : ℝ) : ℝ :=
  ((1 + k * t) ^ r + w * (1 + (-k / w) * t) ^ r) / (1 + w)

private noncomputable def oneOutlierMomentDeriv (w r k t : ℝ) : ℝ :=
  (k * r * (1 + k * t) ^ (r - 1) +
    w * ((-k / w) * r * (1 + (-k / w) * t) ^ (r - 1))) / (1 + w)

private theorem affineDeriv (k t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 + k * s) k t := by
  simpa using ((hasDerivAt_id t).const_mul k).const_add 1

private theorem hasDerivAt_oneOutlierMoment {w r k t : ℝ} (hr : 1 ≤ r) :
    HasDerivAt (oneOutlierMoment w r k) (oneOutlierMomentDeriv w r k t) t := by
  have h := (affineDeriv k t).rpow_const (p := r) (Or.inr hr)
  have h' := (affineDeriv (-k / w) t).rpow_const (p := r) (Or.inr hr)
  exact (h.add (h'.const_mul w)).div_const (1 + w)

private theorem oneOutlierMoment_zero {w r k : ℝ} (hw : 0 < w) :
    oneOutlierMoment w r k 0 = 1 := by
  simp [oneOutlierMoment, (by linarith : 1 + w ≠ 0)]

private theorem oneOutlierMomentDeriv_zero {w r k : ℝ} (hw : 0 < w) :
    oneOutlierMomentDeriv w r k 0 = 0 := by
  simp only [oneOutlierMomentDeriv, mul_zero, add_zero, Real.one_rpow, mul_one]
  field_simp [hw.ne']
  ring

private theorem hasDerivAt_oneOutlierMomentDeriv_zero {w r k : ℝ} (hw : 0 < w) :
    HasDerivAt (oneOutlierMomentDeriv w r k) (k ^ 2 * r * (r - 1) / w) 0 := by
  have h := (affineDeriv k 0).rpow_const (p := r - 1) (Or.inl (by simp))
  have h' := (affineDeriv (-k / w) 0).rpow_const (p := r - 1) (Or.inl (by simp))
  have hder := ((h.const_mul (k * r)).add
    ((h'.const_mul ((-k / w) * r)).const_mul w)).div_const (1 + w)
  change HasDerivAt (oneOutlierMomentDeriv w r k) _ 0 at hder
  convert hder using 1
  simp only [mul_zero, add_zero, Real.one_rpow, mul_one]
  field_simp
  ring

private theorem secondDeriv_nonneg_of_localMin {f g : ℝ → ℝ} {d : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g d 0) (hg0 : g 0 = 0)
    (hmin : ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t) :
    0 ≤ d := by
  by_contra! hd
  have hsign : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * g t < 0 := by
    have h := hg.tendsto_slope_zero_right.eventually (gt_mem_nhds hd)
    simpa only [gt_iff_lt, zero_add, hg0, sub_zero, smul_eq_mul] using h
  obtain ⟨b, hb, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hsign.and (hmin.filter_mono nhdsWithin_le_nhds))
  have hb0 : 0 < b := hb
  have ht : b / 2 ∈ Ioo (0 : ℝ) b := ⟨by linarith, by linarith⟩
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope f g ht.1
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  have hc' : c ∈ Ioo (0 : ℝ) b := ⟨hc.1, hc.2.trans ht.2⟩
  have hgc : g c < 0 := neg_of_mul_neg_right (hsmall hc').1 (inv_nonneg.mpr hc.1.le)
  have hnonneg : 0 ≤ (f (b / 2) - f 0) / (b / 2 - 0) :=
    div_nonneg (sub_nonneg.mpr (hsmall ht).2) (by linarith)
  exact hgc.not_ge (heq ▸ hnonneg)

/-- One-outlier contraction near constants forces the quadratic correlation bound. -/
theorem localBound_of_oneOutlier {w p q lam : ℝ} (hw : 0 < w) (hp : 1 < p)
    (hpq : p ≤ q)
    (htest : ∀ᶠ t in 𝓝 (0 : ℝ),
      oneOutlierMoment w q lam t ≤ (oneOutlierMoment w p 1 t) ^ (q / p)) :
    lam ^ 2 * (q - 1) ≤ p - 1 := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hp0.trans_le hpq
  have hpq' : 1 ≤ q / p := (le_div_iff₀ hp0).mpr (by simpa using hpq)
  let f t := (oneOutlierMoment w p 1 t) ^ (q / p) - oneOutlierMoment w q lam t
  let g t := oneOutlierMomentDeriv w p 1 t * (q / p) *
    (oneOutlierMoment w p 1 t) ^ (q / p - 1) - oneOutlierMomentDeriv w q lam t
  have hf t : HasDerivAt f (g t) t := by
    exact (((hasDerivAt_oneOutlierMoment hp.le).rpow_const (p := q / p) (Or.inr hpq'))).sub
      (hasDerivAt_oneOutlierMoment (hp.le.trans hpq))
  have hg0 : g 0 = 0 := by simp [g, oneOutlierMomentDeriv_zero hw]
  have hf0 : f 0 = 0 := by simp [f, oneOutlierMoment_zero hw]
  have hinner : (oneOutlierMoment w p 1 0) ≠ 0 := by simp [oneOutlierMoment_zero hw]
  have hpow := (hasDerivAt_oneOutlierMoment (w := w) (k := 1) (t := 0) hp.le).rpow_const
    (p := q / p - 1) (Or.inl hinner)
  have hprod := ((hasDerivAt_oneOutlierMomentDeriv_zero (k := 1) (r := p) hw).mul_const
    (q / p)).mul hpow
  have hdiff := hprod.sub (hasDerivAt_oneOutlierMomentDeriv_zero (k := lam) (r := q) hw)
  have hg : HasDerivAt g (q / w * ((p - 1) - lam ^ 2 * (q - 1))) 0 := by
    change HasDerivAt g _ 0 at hdiff
    convert hdiff using 1
    simp only [oneOutlierMomentDeriv_zero hw, oneOutlierMoment_zero hw, Real.one_rpow,
      one_pow, zero_mul, mul_zero, mul_one, add_zero]
    field_simp
  have hmin : ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t := by
    filter_upwards [htest] with t ht
    simpa [hf0, f] using sub_nonneg.mpr ht
  have hn := secondDeriv_nonneg_of_localMin hf hg hg0 hmin
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (div_pos hq0 hw))

end InfoTheory.HypercontractivityRibbonDiscreteSupport
