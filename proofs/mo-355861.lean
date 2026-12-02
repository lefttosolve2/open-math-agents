import OMAStatements.S_mo_355861
import Mathlib

namespace W236c
open MeasureTheory

def sqr (p : ℤ × ℤ) : Set ℂ :=
  {z | z.re ∈ Set.Ico (p.1 : ℝ) (p.1 + 1) ∧ z.im ∈ Set.Ico (p.2 : ℝ) (p.2 + 1)}

lemma sqr_eq (p : ℤ × ℤ) : sqr p = Complex.measurableEquivRealProd ⁻¹'
    (Set.Ico (p.1 : ℝ) (p.1 + 1) ×ˢ Set.Ico (p.2 : ℝ) (p.2 + 1)) := by
  ext z; simp [sqr]

lemma sqr_meas (p : ℤ × ℤ) : MeasurableSet (sqr p) := by
  rw [sqr_eq]
  exact Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)

lemma vol_sqr (p : ℤ × ℤ) : volume (sqr p) = 1 := by
  rw [sqr_eq, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp

lemma sqr_disj (p q : ℤ × ℤ) (h : p ≠ q) : Disjoint (sqr p) (sqr q) := by
  rw [Set.disjoint_left]
  rintro z ⟨⟨h1, h2⟩, h3, h4⟩ ⟨⟨h5, h6⟩, h7, h8⟩
  apply h
  have e1 : ⌊z.re⌋ = p.1 := Int.floor_eq_iff.mpr ⟨h1, h2⟩
  have e2 : ⌊z.re⌋ = q.1 := Int.floor_eq_iff.mpr ⟨h5, h6⟩
  have e3 : ⌊z.im⌋ = p.2 := Int.floor_eq_iff.mpr ⟨h3, h4⟩
  have e4 : ⌊z.im⌋ = q.2 := Int.floor_eq_iff.mpr ⟨h7, h8⟩
  exact Prod.ext (e1.symm.trans e2) (e3.symm.trans e4)

lemma norm_le_of (w : ℂ) (R : ℝ) (hR : 0 ≤ R) (h : w.re ^ 2 + w.im ^ 2 ≤ R ^ 2) : ‖w‖ ≤ R := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg w) hR two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply]
  nlinarith

lemma sq_lt_of (w : ℂ) (R : ℝ) (h : ‖w‖ < R) : w.re ^ 2 + w.im ^ 2 < R ^ 2 := by
  have h0 := norm_nonneg w
  have : ‖w‖ ^ 2 < R ^ 2 := by nlinarith
  rw [Complex.sq_norm, Complex.normSq_apply] at this
  nlinarith

lemma near (z : ℂ) (p : ℤ × ℤ) (hz : z ∈ sqr p) : ‖z - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ < 2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  simp
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

end W236c

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_355861.main := by
  refine ⟨8 * Real.pi, fun R hR => ?_⟩
  set S := ((Finset.Icc (-⌈R⌉) ⌈R⌉ ×ˢ Finset.Icc (-⌈R⌉) ⌈R⌉).filter
    (fun p : ℤ × ℤ => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2)) with hS
  have hN : OMA.S_mo_355861.latticeCount R = S.card := rfl
  set U := ⋃ p ∈ S, W236c.sqr p with hU
  have hvol : volume U = (S.card : ENNReal) := by
    rw [hU, measure_biUnion_finset (fun p _ q _ hpq => W236c.sqr_disj p q hpq)
      (fun p _ => W236c.sqr_meas p)]
    simp [W236c.vol_sqr]
  have hw : ∀ p : ℤ × ℤ, ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).re = p.1 ∧
      ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im = p.2 := by
    intro p; simp
  have hup : U ⊆ Metric.ball 0 (R + 2) := by
    intro z hz
    rw [hU, Set.mem_iUnion₂] at hz
    obtain ⟨p, hp, hzp⟩ := hz
    rw [hS, Finset.mem_filter] at hp
    have h1 := W236c.near z p hzp
    have h2 := W236c.norm_le_of ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) R (by linarith)
      (by rw [(hw p).1, (hw p).2]; exact hp.2)
    have h3 := norm_sub_norm_le z ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
    rw [mem_ball_zero_iff]
    linarith
  have hlow : Metric.ball 0 (R - 2) ⊆ U := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    set p : ℤ × ℤ := (⌊z.re⌋, ⌊z.im⌋) with hp
    have hzp : z ∈ W236c.sqr p :=
      ⟨⟨Int.floor_le _, Int.lt_floor_add_one _⟩, ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩
    have h1 := W236c.near z p hzp
    have h3 := norm_sub_norm_le ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) z
    rw [norm_sub_rev] at h3
    have h4 := W236c.sq_lt_of ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) R (by linarith)
    rw [(hw p).1, (hw p).2] at h4
    have hc := Int.le_ceil R
    have a1 : (p.1 : ℝ) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (p.2 : ℝ)]
    have a2 : (p.2 : ℝ) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (p.1 : ℝ)]
    have b1 : -R ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ R := ⟨by nlinarith, by nlinarith⟩
    have b2 : -R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ R := ⟨by nlinarith, by nlinarith⟩
    rw [hU, Set.mem_iUnion₂]
    refine ⟨p, ?_, hzp⟩
    rw [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, h4.le⟩
    · exact_mod_cast (show ((-⌈R⌉ : ℤ) : ℝ) ≤ p.1 by push_cast; linarith)
    · exact_mod_cast (show (p.1 : ℝ) ≤ ((⌈R⌉ : ℤ) : ℝ) by linarith)
    · exact_mod_cast (show ((-⌈R⌉ : ℤ) : ℝ) ≤ p.2 by push_cast; linarith)
    · exact_mod_cast (show (p.2 : ℝ) ≤ ((⌈R⌉ : ℤ) : ℝ) by linarith)
  have hfin : ∀ r : ℝ, ENNReal.ofReal r ^ 2 * (NNReal.pi : ENNReal) ≠ ⊤ := fun r =>
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have up : (S.card : ℝ) ≤ (R + 2) ^ 2 * Real.pi := by
    have := (measure_mono hup).trans_eq (Complex.volume_ball 0 (R + 2))
    rw [hvol] at this
    have := ENNReal.toReal_mono (hfin _) this
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)] at this
    simpa using this
  have low : 2 ≤ R → (R - 2) ^ 2 * Real.pi ≤ (S.card : ℝ) := by
    intro h2
    have := (Complex.volume_ball 0 (R - 2)).symm.trans_le (measure_mono hlow)
    rw [hvol] at this
    have := ENNReal.toReal_mono (by simp) this
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)] at this
    simpa using this
  rw [hN, abs_le]
  have hpi := Real.pi_pos
  have h0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  constructor
  · by_cases h2 : 2 ≤ R
    · have := low h2
      nlinarith
    · nlinarith
  · nlinarith
