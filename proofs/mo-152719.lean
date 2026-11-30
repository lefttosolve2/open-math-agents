import OMAStatements.S_mo_152719
import Mathlib

/-!
Disproof for mo-152719. Take `n = 1`, `μ = 1`, `α = 1/4`, so `m(ξ) = 1 / (1 + ‖ξ‖^(1/2))`, which
is not integrable on `ℝ`. For the Gaussian `f_b(v) = exp(-b ‖v‖²)` we have
`𝓕 f_b(ξ) = √(π/b) exp(-π² ‖ξ‖² / b)` and `∫ |f_b| = √(π/b)`, so a bound `C` would give
`∫ m(ξ) exp(-π² ‖ξ‖² / b) dξ ≤ C` for every `b > 0` (evaluate `𝓕⁻¹(m 𝓕 f_b)` at `0`).
With `b = π² s⁴` the integrand is at least `e⁻¹ / (1 + s)` on the ball of radius `s²`, whose
volume is `s²` times that of the unit ball, so the integral grows like `s`; a contradiction.
-/

open MeasureTheory Complex Metric
open scoped FourierTransform

namespace OMA.P_mo_152719

abbrev V := EuclideanSpace ℝ (Fin 1)

lemma finrank_V : Module.finrank ℝ V = 1 := by simp

/-- The Gaussian `exp (-b ‖v‖²)`. -/
noncomputable def gauss (b : ℝ) (v : V) : ℂ := cexp (-(b : ℂ) * ‖v‖ ^ 2)

lemma cpow_half {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ ((((Module.finrank ℝ V : ℕ) : ℂ)) / 2) = ((Real.sqrt x : ℝ) : ℂ) := by
  rw [finrank_V, Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  norm_num

lemma fourier_gauss {b : ℝ} (hb : 0 < b) (w : V) :
    𝓕 (gauss b) w = ((Real.sqrt (Real.pi / b) * Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / b) : ℝ) : ℂ) := by
  have h := fourier_gaussian_innerProductSpace (V := V) (b := (b : ℂ)) (by simpa using hb) w
  unfold gauss
  rw [h]
  have e1 : (Real.pi : ℂ) / (b : ℂ) = ((Real.pi / b : ℝ) : ℂ) := by push_cast; ring
  rw [e1, cpow_half (by positivity)]
  push_cast
  ring_nf

lemma norm_gauss (b : ℝ) (v : V) : ‖gauss b v‖ = Real.exp (-b * ‖v‖ ^ 2) := by
  unfold gauss
  rw [Complex.norm_exp]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma integral_norm_gauss {b : ℝ} (hb : 0 < b) :
    ∫ v : V, ‖gauss b v‖ = Real.sqrt (Real.pi / b) := by
  simp_rw [norm_gauss]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_V, Real.sqrt_eq_rpow]
  norm_num

lemma integrable_gauss {b : ℝ} (hb : 0 < b) : Integrable (gauss b) := by
  have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := (b : ℂ))
    (by simpa using hb) 0 0
  refine this.congr (ae_of_all _ fun v => ?_)
  simp [gauss]

lemma integrable_rgauss {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : V => Real.exp (-b * ‖v‖ ^ 2)) := by
  have := (integrable_gauss hb).norm
  simpa only [norm_gauss] using this

/-- The real integrand. -/
noncomputable def F (b : ℝ) (ξ : V) : ℝ :=
  (1 + ‖ξ‖ ^ (2 * (1 / 4 : ℝ)))⁻¹ * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b)

lemma F_nonneg (b : ℝ) (ξ : V) : 0 ≤ F b ξ := by
  unfold F; positivity

lemma integrable_F {b : ℝ} (hb : 0 < b) : Integrable (F b) := by
  have hg := integrable_rgauss (b := Real.pi ^ 2 / b) (by positivity)
  have hm : AEStronglyMeasurable (fun ξ : V => (1 + ‖ξ‖ ^ (2 * (1 / 4 : ℝ)))⁻¹) := by
    apply Continuous.aestronglyMeasurable
    apply Continuous.inv₀
    · exact continuous_const.add (continuous_norm.rpow_const fun _ => Or.inr (by norm_num))
    · intro ξ; positivity
  have := hg.bdd_mul (c := 1) hm (ae_of_all _ fun ξ => by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply inv_le_one_of_one_le₀
    have : 0 ≤ ‖ξ‖ ^ (2 * (1 / 4 : ℝ)) := by positivity
    linarith)
  refine this.congr (ae_of_all _ fun ξ => ?_)
  simp only [F]
  congr 2
  ring

lemma mul_fourier_eq {b : ℝ} (hb : 0 < b) (ξ : V) :
    S_mo_152719.multiplier 1 1 (1 / 4) ξ * 𝓕 (gauss b) ξ =
      ((Real.sqrt (Real.pi / b) * F b ξ : ℝ) : ℂ) := by
  rw [fourier_gauss hb]
  simp only [S_mo_152719.multiplier, F]
  push_cast
  ring

lemma norm_fourierInv_eq {b : ℝ} (hb : 0 < b) :
    ‖𝓕⁻ (fun ξ => S_mo_152719.multiplier 1 1 (1 / 4) ξ * 𝓕 (gauss b) ξ) 0‖ =
      Real.sqrt (Real.pi / b) * ∫ ξ, F b ξ := by
  rw [Real.fourierInv_eq]
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul]
  simp_rw [mul_fourier_eq hb]
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  · rw [integral_const_mul]
  · exact integral_nonneg fun ξ => mul_nonneg (Real.sqrt_nonneg _) (F_nonneg b ξ)

lemma integrable_mul_fourier {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ => S_mo_152719.multiplier 1 1 (1 / 4) ξ * 𝓕 (gauss b) ξ) := by
  simp_rw [mul_fourier_eq hb]
  exact ((integrable_F hb).const_mul _).ofReal

lemma F_lower {s : ℝ} (hs : 1 ≤ s) (ξ : V) (hξ : ξ ∈ ball (0 : V) (s ^ 2)) :
    (1 + s)⁻¹ * Real.exp (-1) ≤ F (Real.pi ^ 2 * s ^ 4) ξ := by
  rw [mem_ball_zero_iff] at hξ
  unfold F
  have h0 : 0 ≤ ‖ξ‖ := norm_nonneg _
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply inv_anti₀ (by positivity)
    have : ‖ξ‖ ^ (2 * (1 / 4 : ℝ)) ≤ s := by
      have e : (2 * (1 / 4 : ℝ)) = 1 / 2 := by norm_num
      rw [e, ← Real.sqrt_eq_rpow]
      calc Real.sqrt ‖ξ‖ ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt hξ.le
        _ = s := Real.sqrt_sq (by linarith)
    linarith
  · apply Real.exp_le_exp.2
    have hs4 : 0 < s ^ 4 := by positivity
    have hp : 0 < Real.pi ^ 2 := by positivity
    have : ‖ξ‖ ^ 2 ≤ s ^ 4 := by
      have := pow_le_pow_left₀ h0 hξ.le 2
      nlinarith
    rw [show -Real.pi ^ 2 * ‖ξ‖ ^ 2 / (Real.pi ^ 2 * s ^ 4) = -(‖ξ‖ ^ 2 / s ^ 4) by
      field_simp]
    rw [neg_le_neg_iff, div_le_one hs4]
    exact this

end OMA.P_mo_152719

open OMA.P_mo_152719 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_152719.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 1 one_pos 1 (1 / 4) one_pos (by norm_num)
  set c0 : ℝ := (volume (ball (0 : V) 1)).toReal with hc0def
  have hc0 : 0 < c0 :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set s : ℝ := max 1 (2 * Real.exp 1 * (|C| + 1) / c0) with hsdef
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs2 : 2 * Real.exp 1 * (|C| + 1) / c0 ≤ s := le_max_right _ _
  set b : ℝ := Real.pi ^ 2 * s ^ 4 with hbdef
  have hb : 0 < b := by positivity
  have key := hC (gauss b) (integrable_gauss hb) (integrable_mul_fourier hb) 0
  rw [norm_fourierInv_eq hb, integral_norm_gauss hb] at key
  have hsq : 0 < Real.sqrt (Real.pi / b) := Real.sqrt_pos.2 (by positivity)
  have hI : (∫ ξ, F b ξ) ≤ C := by
    have : Real.sqrt (Real.pi / b) * (∫ ξ, F b ξ) ≤ Real.sqrt (Real.pi / b) * C := by
      linarith [mul_comm C (Real.sqrt (Real.pi / b))]
    exact le_of_mul_le_mul_left this hsq
  -- lower bound on the ball of radius s^2
  have hball : (volume (ball (0 : V) (s ^ 2))).toReal = s ^ 2 * c0 := by
    rw [Measure.addHaar_ball volume 0 (by positivity), finrank_V, pow_one,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hlow : (1 + s)⁻¹ * Real.exp (-1) * (volume (ball (0 : V) (s ^ 2))).toReal ≤
      ∫ ξ, F b ξ := by
    calc (1 + s)⁻¹ * Real.exp (-1) * (volume (ball (0 : V) (s ^ 2))).toReal
        ≤ ∫ ξ in ball (0 : V) (s ^ 2), F b ξ := by
          apply setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne
          · intro ξ hξ; exact F_lower hs1 ξ hξ
          · exact (integrable_F hb).integrableOn
      _ ≤ ∫ ξ, F b ξ :=
          setIntegral_le_integral (integrable_F hb) (ae_of_all _ (F_nonneg b))
  rw [hball] at hlow
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hem : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  -- (1+s)⁻¹ e⁻¹ s² c0 ≥ s c0 / (2 e) ≥ |C| + 1
  have h1 : s * c0 / (2 * Real.exp 1) ≤ (1 + s)⁻¹ * Real.exp (-1) * (s ^ 2 * c0) := by
    rw [hem]
    rw [div_le_iff₀ (by positivity)]
    have h1s : 0 < 1 + s := by linarith
    field_simp
    nlinarith [mul_pos hc0 (show (0:ℝ) < s by linarith)]
  have h2 : |C| + 1 ≤ s * c0 / (2 * Real.exp 1) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ hc0] at hs2
    linarith
  have := le_abs_self C
  linarith
