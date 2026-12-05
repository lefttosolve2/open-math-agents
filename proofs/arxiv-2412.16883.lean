import OMAStatements.S_arxiv_2412_16883
import Mathlib

open MeasureTheory Filter Topology
open OMA.S_arxiv_2412_16883

namespace H1Aux2412

lemma gauss_lip (a b : ℝ) :
    |Real.exp (-(a ^ 2) / 2) - Real.exp (-(b ^ 2) / 2)| ≤ |a - b| := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / 2))
      (Real.exp (-(x ^ 2) / 2) * (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      have e : -(((2 : ℕ) : ℝ) * x ^ (2 - 1)) / 2 = -x := by
        rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat]; ring
      exact this.congr_deriv e
    exact h1.exp
  have hbound : ∀ x ∈ (Set.univ : Set ℝ),
      ‖deriv (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) x‖ ≤ 1 := by
    intro x _
    rw [(hd x).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have h2 : |x| ≤ Real.exp (x ^ 2 / 2) := by
      have := Real.add_one_le_exp (x ^ 2 / 2)
      nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    have h3 : Real.exp (-(x ^ 2) / 2) * Real.exp (x ^ 2 / 2) = 1 := by
      rw [← Real.exp_add]
      have : -(x ^ 2) / 2 + x ^ 2 / 2 = 0 := by ring
      rw [this, Real.exp_zero]
    calc Real.exp (-(x ^ 2) / 2) * |x|
        ≤ Real.exp (-(x ^ 2) / 2) * Real.exp (x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = 1 := h3
  have := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hd x).differentiableAt) hbound convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa only [one_mul, Real.norm_eq_abs] using this

lemma sqrt_sub_sq_le (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 ≤ |p - q| := by
  have ha := Real.sqrt_nonneg p
  have hb := Real.sqrt_nonneg q
  have hpa := Real.sq_sqrt hp
  have hqb := Real.sq_sqrt hq
  rcases le_total q p with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    have h' : Real.sqrt q ≤ Real.sqrt p := Real.sqrt_le_sqrt h
    nlinarith [mul_nonneg hb (sub_nonneg.2 h')]
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    have h' : Real.sqrt p ≤ Real.sqrt q := Real.sqrt_le_sqrt h
    nlinarith [mul_nonneg ha (sub_nonneg.2 h')]

variable {X : Type} [MeasurableSpace X] {d : ℕ}

lemma lik_meas (y : EuclideanSpace ℝ (Fin d)) (F : X → EuclideanSpace ℝ (Fin d))
    (hF : Measurable F) : Measurable (fun w => likelihood y F w) := by
  unfold likelihood
  fun_prop

lemma lik_pos (y : EuclideanSpace ℝ (Fin d)) (F : X → EuclideanSpace ℝ (Fin d)) (w : X) :
    0 < likelihood y F w := Real.exp_pos _

lemma lik_le (y : EuclideanSpace ℝ (Fin d)) (F : X → EuclideanSpace ℝ (Fin d)) (w : X) :
    likelihood y F w ≤ 1 := by
  unfold likelihood
  rw [Real.exp_le_one_iff]
  have := sq_nonneg ‖y - F w‖
  linarith

lemma lik_int (μ : Measure X) [IsProbabilityMeasure μ] (y : EuclideanSpace ℝ (Fin d))
    (F : X → EuclideanSpace ℝ (Fin d)) (hF : Measurable F) :
    Integrable (fun w => likelihood y F w) μ := by
  refine Integrable.of_bound (lik_meas y F hF).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (lik_pos y F w)]
  exact lik_le y F w

lemma ev_pos (μ : Measure X) [IsProbabilityMeasure μ] (y : EuclideanSpace ℝ (Fin d))
    (F : X → EuclideanSpace ℝ (Fin d)) (hF : Measurable F) : 0 < evidence μ y F := by
  have h := lik_int μ y F hF
  exact integral_exp_pos (μ := μ) (f := fun w => -(‖y - F w‖ ^ 2) / 2) h

lemma hell_bound (μ : Measure X) [IsProbabilityMeasure μ] (y : EuclideanSpace ℝ (Fin d))
    (G H : X → EuclideanSpace ℝ (Fin d)) (hG : Measurable G) (hHm : Measurable H)
    (ε : ℝ) (hεpos : 0 < ε) (hε : eLpNorm (H - G) 2 μ ≤ ENNReal.ofReal ε) :
    hellinger μ y G H ≤ Real.sqrt (ε / evidence μ y G) := by
  have hZp : 0 < evidence μ y G := ev_pos μ y G hG
  have hZ'p : 0 < evidence μ y H := ev_pos μ y H hHm
  have hdiffint : Integrable (fun w => |likelihood y G w - likelihood y H w|) μ :=
    ((lik_int μ y G hG).sub (lik_int μ y H hHm)).abs
  have hmemLp : MemLp (H - G) 2 μ :=
    ⟨(hHm.sub hG).aestronglyMeasurable, lt_of_le_of_lt hε ENNReal.ofReal_lt_top⟩
  have hint1 : Integrable (H - G) μ := hmemLp.integrable (by norm_num)
  have hnorm : ∫ w, ‖(H - G) w‖ ∂μ ≤ ε := by
    have h1 : eLpNorm (H - G) 1 μ ≤ eLpNorm (H - G) 2 μ :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (hHm.sub hG).aestronglyMeasurable
    have h2 : eLpNorm (H - G) 1 μ ≤ ENNReal.ofReal ε := h1.trans hε
    rw [integral_norm_eq_lintegral_enorm (hHm.sub hG).aestronglyMeasurable]
    rw [eLpNorm_one_eq_lintegral_enorm] at h2
    exact ENNReal.toReal_le_of_le_ofReal hεpos.le h2
  have hpt : ∀ w, |likelihood y G w - likelihood y H w| ≤ ‖(H - G) w‖ := by
    intro w
    unfold likelihood
    refine (gauss_lip ‖y - G w‖ ‖y - H w‖).trans ?_
    refine (abs_norm_sub_norm_le (y - G w) (y - H w)).trans (le_of_eq ?_)
    show ‖y - G w - (y - H w)‖ = ‖H w - G w‖
    congr 1
    abel
  have hδε : ∫ w, |likelihood y G w - likelihood y H w| ∂μ ≤ ε :=
    (integral_mono hdiffint hint1.norm (fun w => hpt w)).trans hnorm
  have hZdiff : |evidence μ y H - evidence μ y G| ≤
      ∫ w, |likelihood y G w - likelihood y H w| ∂μ := by
    unfold evidence
    rw [← integral_sub (lik_int μ y H hHm) (lik_int μ y G hG)]
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    exact abs_sub_comm _ _
  have hmain : ∫ w, (Real.sqrt (likelihood y G w / evidence μ y G) -
      Real.sqrt (likelihood y H w / evidence μ y H)) ^ 2 ∂μ ≤
      2 * (∫ w, |likelihood y G w - likelihood y H w| ∂μ) / evidence μ y G := by
    have hg_int : Integrable (fun w => |likelihood y G w - likelihood y H w| / evidence μ y G +
        likelihood y H w * |1 / evidence μ y G - 1 / evidence μ y H|) μ :=
      (hdiffint.div_const _).add ((lik_int μ y H hHm).mul_const _)
    have hle : ∀ w, (Real.sqrt (likelihood y G w / evidence μ y G) -
        Real.sqrt (likelihood y H w / evidence μ y H)) ^ 2 ≤
        |likelihood y G w - likelihood y H w| / evidence μ y G +
        likelihood y H w * |1 / evidence μ y G - 1 / evidence μ y H| := by
      intro w
      refine (sqrt_sub_sq_le _ _ (div_nonneg (lik_pos y G w).le hZp.le)
        (div_nonneg (lik_pos y H w).le hZ'p.le)).trans ?_
      have e : likelihood y G w / evidence μ y G - likelihood y H w / evidence μ y H =
          (likelihood y G w - likelihood y H w) / evidence μ y G +
          likelihood y H w * (1 / evidence μ y G - 1 / evidence μ y H) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_div, abs_mul, abs_of_pos hZp, abs_of_pos (lik_pos y H w)]
    have hstep1 := integral_mono_of_nonneg (μ := μ)
      (Filter.Eventually.of_forall fun w => sq_nonneg (Real.sqrt (likelihood y G w / evidence μ y G) -
        Real.sqrt (likelihood y H w / evidence μ y H))) hg_int (Filter.Eventually.of_forall hle)
    have hstep2 : ∫ w, (|likelihood y G w - likelihood y H w| / evidence μ y G +
        likelihood y H w * |1 / evidence μ y G - 1 / evidence μ y H|) ∂μ =
        (∫ w, |likelihood y G w - likelihood y H w| ∂μ) / evidence μ y G +
        evidence μ y H * |1 / evidence μ y G - 1 / evidence μ y H| := by
      rw [integral_add (hdiffint.div_const _) ((lik_int μ y H hHm).mul_const _),
        integral_div, integral_mul_const] <;> rfl
    have hstep3 : evidence μ y H * |1 / evidence μ y G - 1 / evidence μ y H| =
        |evidence μ y H - evidence μ y G| / evidence μ y G := by
      have e : (1 / evidence μ y G - 1 / evidence μ y H) =
          (evidence μ y H - evidence μ y G) / (evidence μ y G * evidence μ y H) := by
        field_simp
      rw [e, abs_div, abs_of_pos (mul_pos hZp hZ'p)]
      field_simp
    have hstep4 := div_le_div_of_nonneg_right hZdiff hZp.le
    have e2 : 2 * (∫ w, |likelihood y G w - likelihood y H w| ∂μ) / evidence μ y G =
        (∫ w, |likelihood y G w - likelihood y H w| ∂μ) / evidence μ y G +
        (∫ w, |likelihood y G w - likelihood y H w| ∂μ) / evidence μ y G := by ring
    rw [e2]
    refine hstep1.trans ?_
    rw [hstep2, hstep3]
    linarith
  unfold hellinger
  apply Real.sqrt_le_sqrt
  have h5 : 2 * (∫ w, |likelihood y G w - likelihood y H w| ∂μ) / evidence μ y G ≤
      2 * ε / evidence μ y G := by gcongr
  have e3 : 2 * ε / evidence μ y G = 2 * (ε / evidence μ y G) := by ring
  linarith [hmain]

end H1Aux2412

open H1Aux2412 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16883.main := by
  intro X _ μ _ d y G Gε hG hGε hε
  have h0 : Tendsto (fun ε : ℝ => Real.sqrt (ε / evidence μ y G)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => Real.sqrt (ε / evidence μ y G)) := by fun_prop
    have := hc.tendsto 0
    simp only [zero_div, Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · exact Filter.Eventually.of_forall fun ε => Real.sqrt_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with ε hε'
    exact hell_bound μ y G (Gε ε) hG (hGε ε) ε hε' (hε ε hε')
