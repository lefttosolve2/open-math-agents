import OMAStatements.S_mo_83168
import Mathlib

namespace OMA.X_mo_83168

open OMA.S_mo_83168 MeasureTheory
open scoped Real


lemma sum0 (x : H 3) : (x : EuclideanSpace ℝ (Fin 3)) 0 + (x : EuclideanSpace ℝ (Fin 3)) 1 + (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
  have h := x.2
  simp only [H, LinearMap.mem_ker, sumFun, LinearMap.coe_mk, AddHom.coe_mk] at h
  simpa [Fin.sum_univ_three] using h

noncomputable def toC (x : H 3) : ℂ :=
  ⟨((x : EuclideanSpace ℝ (Fin 3)) 0 - (x : EuclideanSpace ℝ (Fin 3)) 1) / √2, ((x : EuclideanSpace ℝ (Fin 3)) 0 + (x : EuclideanSpace ℝ (Fin 3)) 1 - 2 * (x : EuclideanSpace ℝ (Fin 3)) 2) / (√2 * √3)⟩

noncomputable def eL : H 3 →ₗ[ℝ] ℂ where
  toFun := toC
  map_add' x y := by
    apply Complex.ext <;> simp [toC] <;> ring
  map_smul' c x := by
    apply Complex.ext <;> simp [toC] <;> ring

lemma s2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma s3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma p2 : (0 : ℝ) < √2 := by positivity
lemma p3 : (0 : ℝ) < √3 := by positivity

lemma norm_toC (x : H 3) : ‖toC x‖ = ‖x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hx : ‖x‖ = ‖(x : EuclideanSpace ℝ (Fin 3))‖ := rfl
  rw [hx, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [toC, Real.norm_eq_abs, sq_abs]
  have h0 := sum0 x
  have a2 := s2
  have a3 := s3
  have ha := p2.ne'
  have hb := p3.ne'
  field_simp
  rw [a2, a3]
  have : (x : EuclideanSpace ℝ (Fin 3)) 2 = -(x : EuclideanSpace ℝ (Fin 3)) 0 - (x : EuclideanSpace ℝ (Fin 3)) 1 := by linarith
  rw [this]
  ring

noncomputable def eI : H 3 →ₗᵢ[ℝ] ℂ := { eL with norm_map' := norm_toC }

lemma eI_surj : Function.Surjective eI := by
  intro z
  have ha := p2.ne'
  have hb := p3.ne'
  have a2 := s2
  have a3 := s3
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![z.re / √2 + z.im / (√2 * √3), -z.re / √2 + z.im / (√2 * √3),
    -2 * z.im / (√2 * √3)]
  have hv : v ∈ H 3 := by
    simp only [H, LinearMap.mem_ker, sumFun, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three]
    simp [v]
    ring
  refine ⟨⟨v, hv⟩, ?_⟩
  apply Complex.ext
  · change (v 0 - v 1) / √2 = z.re
    simp [v]
    field_simp
    rw [a2]
    ring
  · change (v 0 + v 1 - 2 * v 2) / (√2 * √3) = z.im
    simp [v]
    field_simp
    rw [a2, a3]
    ring

noncomputable def e : H 3 ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.ofSurjective eI eI_surj

lemma e_re (x : H 3) : (e x).re = ((x : EuclideanSpace ℝ (Fin 3)) 0 - (x : EuclideanSpace ℝ (Fin 3)) 1) / √2 := rfl
lemma e_im (x : H 3) : (e x).im = ((x : EuclideanSpace ℝ (Fin 3)) 0 + (x : EuclideanSpace ℝ (Fin 3)) 1 - 2 * (x : EuclideanSpace ℝ (Fin 3)) 2) / (√2 * √3) := rfl

lemma det_eq (p : Fin (3 - 2) → H 3) (x : H 3) :
    (detMat 3 p x).det = 3 * ((p 0 : EuclideanSpace ℝ (Fin 3)) 0 * (x : EuclideanSpace ℝ (Fin 3)) 1 - (p 0 : EuclideanSpace ℝ (Fin 3)) 1 * (x : EuclideanSpace ℝ (Fin 3)) 0) := by
  rw [Matrix.det_fin_three]
  simp [detMat]
  have h1 := sum0 (p 0)
  have h2 := sum0 x
  have e1 : (p 0 : EuclideanSpace ℝ (Fin 3)) 2 = -(p 0 : EuclideanSpace ℝ (Fin 3)) 0 - (p 0 : EuclideanSpace ℝ (Fin 3)) 1 := by linarith
  have e2 : (x : EuclideanSpace ℝ (Fin 3)) 2 = -(x : EuclideanSpace ℝ (Fin 3)) 0 - (x : EuclideanSpace ℝ (Fin 3)) 1 := by linarith
  rw [e1, e2]
  ring

lemma int_r : ∫⁻ r in Set.Ioo (0:ℝ) 1, ENNReal.ofReal r = ENNReal.ofReal (1 / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  · exact (continuous_id.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Set.Ioo_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => le_of_lt hr.1

lemma vol_polar (S : Set ℂ) (hS : MeasurableSet S) (J : Set ℝ) (hJ : MeasurableSet J)
    (hJsub : J ⊆ Set.Ioo (-π) π)
    (hiff : ∀ r t : ℝ, 0 < r → -π < t → t < π →
      ((r : ℂ) * (Real.cos t + Real.sin t * Complex.I) ∈ S ↔ r < 1 ∧ t ∈ J)) :
    volume S = ENNReal.ofReal (1 / 2) * volume J := by
  rw [← lintegral_indicator_one hS, ← Complex.lintegral_comp_polarCoord_symm]
  have hT : MeasurableSet polarCoord.target :=
    polarCoord.open_target.measurableSet
  have hK : MeasurableSet (Set.Ioo (0:ℝ) 1 ×ˢ J) := measurableSet_Ioo.prod hJ
  rw [setLIntegral_congr_fun hT
    (g := (Set.Ioo (0:ℝ) 1 ×ˢ J).indicator (fun p => ENNReal.ofReal p.1)) ?_]
  · rw [lintegral_indicator hK, Measure.restrict_restrict hK]
    rw [Set.inter_eq_left.2 ?_]
    · rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
      simp_rw [setLIntegral_const]
      rw [lintegral_mul_const _ (by fun_prop), int_r]
    · rintro ⟨r, t⟩ ⟨⟨h0, _⟩, ht⟩
      rw [polarCoord_target]
      exact ⟨h0, hJsub ht⟩
  · rintro ⟨r, t⟩ hp
    rw [polarCoord_target] at hp
    obtain ⟨hr, ht1, ht2⟩ := hp
    simp only [Complex.polarCoord_symm_apply, Set.indicator, Pi.one_apply, smul_eq_mul,
      Set.mem_prod, Set.mem_Ioo]
    have := hiff r t hr ht1 ht2
    rw [Complex.polarCoord_symm_apply]
    have hmem : (r, t) ∈ Set.Ioo (0:ℝ) 1 ×ˢ J ↔ r < 1 ∧ t ∈ J := by
      simp only [Set.mem_prod, Set.mem_Ioo]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hr, h.1⟩, h.2⟩⟩
    by_cases h : r < 1 ∧ t ∈ J
    · rw [if_pos (this.2 h), if_pos (hmem.2 h), mul_one]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg (fun h' => h (hmem.1 h')), mul_zero]

open Real in
noncomputable def ψ : ℝ := Real.arctan (√3 / 2)

lemma ψ_pos : 0 < ψ := Real.arctan_pos.2 (by positivity)
lemma ψ_lt : ψ < π / 2 := Real.arctan_lt_pi_div_two _
lemma cosψ_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith [ψ_pos, Real.pi_pos], ψ_lt⟩
lemma tanψ : 2 * Real.sin ψ = √3 * Real.cos ψ := by
  have h := Real.tan_arctan (√3 / 2)
  rw [Real.tan_eq_sin_div_cos] at h
  change Real.sin ψ / Real.cos ψ = √3 / 2 at h
  rw [div_eq_iff cosψ_pos.ne'] at h
  linarith
lemma cos2ψ : Real.cos (2 * ψ) = 1 / 7 := by
  rw [Real.cos_two_mul]
  have h := Real.cos_sq_arctan (√3 / 2)
  change Real.cos ψ ^ 2 = _ at h
  rw [h, div_pow, s3]
  norm_num

lemma key_sin (t : ℝ) :
    Real.cos ψ * (2 * Real.sin t - √3 * Real.cos t) = 2 * Real.sin (t - ψ) := by
  rw [Real.sin_sub]
  linear_combination (Real.cos t) * tanψ

lemma angle_iff (t : ℝ) (h1 : -π < t) (h2 : t < π) :
    (0 ≤ Real.sin t ∧ √3 * Real.cos t ≤ 2 * Real.sin t) ↔ ψ ≤ t := by
  have hk := key_sin t
  have hc := cosψ_pos
  constructor
  · rintro ⟨hs, hc2⟩
    by_contra hlt
    push Not at hlt
    rcases lt_or_ge t 0 with ht | ht
    · linarith [Real.sin_neg_of_neg_of_neg_pi_lt ht h1]
    · have : Real.sin (t - ψ) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [ψ_lt, Real.pi_pos])
      nlinarith
  · intro hψ
    have hs : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ψ_pos]) h2.le
    have hs2 : 0 ≤ Real.sin (t - ψ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ψ_pos])
    refine ⟨hs, ?_⟩
    by_contra hlt
    push Not at hlt
    nlinarith

def Ssec : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im ∧ √3 * z.re ≤ 2 * z.im}

lemma polar_parts (r t : ℝ) (hr : 0 < r) :
    ‖(r : ℂ) * (Real.cos t + Real.sin t * Complex.I)‖ = r ∧
    ((r : ℂ) * (Real.cos t + Real.sin t * Complex.I)).re = r * Real.cos t ∧
    ((r : ℂ) * (Real.cos t + Real.sin t * Complex.I)).im = r * Real.sin t := by
  refine ⟨?_, by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re],
    by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have := Complex.norm_cos_add_sin_mul_I t
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at this
  rw [this, mul_one]

lemma vol_sec : volume Ssec = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (π - ψ) := by
  rw [← Real.volume_Ico]
  refine vol_polar Ssec ?_ _ measurableSet_Ico ?_ ?_
  · show MeasurableSet ({z : ℂ | ‖z‖ < 1} ∩ ({z | 0 ≤ z.im} ∩ {z | √3 * z.re ≤ 2 * z.im}))
    exact (isOpen_lt continuous_norm continuous_const).measurableSet.inter
      ((isClosed_le continuous_const Complex.continuous_im).measurableSet.inter
        (isClosed_le (continuous_const.mul Complex.continuous_re)
          (continuous_const.mul Complex.continuous_im)).measurableSet)
  · intro t ht
    exact ⟨by linarith [ψ_pos, ht.1, Real.pi_pos], ht.2⟩
  · intro r t hr h1 h2
    obtain ⟨hn, hre, him⟩ := polar_parts r t hr
    simp only [Ssec, Set.mem_ofPred_eq, hn, hre, him, Set.mem_Ico]
    rw [← angle_iff t h1 h2]
    constructor
    · rintro ⟨a, b, c⟩
      refine ⟨a, ⟨?_, ?_⟩, h2⟩
      · nlinarith
      · nlinarith
    · rintro ⟨a, ⟨b, c⟩, _⟩
      refine ⟨a, by positivity, by nlinarith⟩

lemma vol_ball : volume (Metric.ball (0 : ℂ) 1) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (π - -π) := by
  rw [← Real.volume_Ioo]
  refine vol_polar _ measurableSet_ball _ measurableSet_Ioo subset_rfl ?_
  intro r t hr h1 h2
  obtain ⟨hn, -, -⟩ := polar_parts r t hr
  simp only [mem_ball_zero_iff, hn, Set.mem_Ioo]
  tauto


lemma Ssec_meas : MeasurableSet Ssec := by
  show MeasurableSet ({z : ℂ | ‖z‖ < 1} ∩ ({z | 0 ≤ z.im} ∩ {z | √3 * z.re ≤ 2 * z.im}))
  exact (isOpen_lt continuous_norm continuous_const).measurableSet.inter
    ((isClosed_le continuous_const Complex.continuous_im).measurableSet.inter
      (isClosed_le (continuous_const.mul Complex.continuous_re)
        (continuous_const.mul Complex.continuous_im)).measurableSet)

noncomputable def u : H 3 :=
  ⟨WithLp.toLp 2 ![1, -1, 0], by simp [H, sumFun, Fin.sum_univ_three]⟩
noncomputable def w : H 3 :=
  ⟨WithLp.toLp 2 ![3, -1, -2], by simp [H, sumFun, Fin.sum_univ_three]; norm_num⟩

lemma u_mem : u ∈ Lam 3 := by
  refine ⟨![1, -1, 0], ?_⟩
  show WithLp.toLp 2 ![1, -1, 0] = WithLp.toLp 2 _
  congr 1
  funext i
  fin_cases i <;> simp [Fin.sum_univ_three]

lemma w_mem : w ∈ Lam 3 := by
  refine ⟨![3, -1, -2], ?_⟩
  show WithLp.toLp 2 ![3, -1, -2] = WithLp.toLp 2 _
  congr 1
  funext i
  fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

def Cn : Set (H 3) := halfSpace 3 (fun _ => u) true ∩ halfSpace 3 (fun _ => w) true

lemma Cn_cone : IsIntPolyCone 3 Cn :=
  .inter (.half _ (fun _ => u_mem) true) (.half _ (fun _ => w_mem) true)

lemma Cn_ball : Cn ∩ Metric.ball 0 1 = e ⁻¹' Ssec := by
  ext x
  have hd1 := det_eq (fun _ => u) x
  have hd2 := det_eq (fun _ => w) x
  simp only [Cn, halfSpace, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Ssec,
    mem_ball_zero_iff, LinearIsometryEquiv.norm_map, e_re, e_im, hd1, hd2]
  simp only [u, w, if_true, one_mul]
  simp
  have h0 := sum0 x
  have hc : (0 : ℝ) < √2 * √3 := by positivity
  have i1 : 0 ≤ ((x : EuclideanSpace ℝ (Fin 3)) 0 + (x : EuclideanSpace ℝ (Fin 3)) 1 - 2 * (x : EuclideanSpace ℝ (Fin 3)) 2) / (√2 * √3) ↔
      0 ≤ (x : EuclideanSpace ℝ (Fin 3)) 0 + (x : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [le_div_iff₀ hc, zero_mul]
    constructor <;> intro <;> linarith
  have hl : √3 * (((x : EuclideanSpace ℝ (Fin 3)) 0 - (x : EuclideanSpace ℝ (Fin 3)) 1) / √2) =
      (3 * ((x : EuclideanSpace ℝ (Fin 3)) 0 - (x : EuclideanSpace ℝ (Fin 3)) 1)) / (√2 * √3) := by
    rw [eq_div_iff hc.ne']
    field_simp
    linear_combination ((x : EuclideanSpace ℝ (Fin 3)) 0 - (x : EuclideanSpace ℝ (Fin 3)) 1) * s3
  have i2 : √3 * (((x : EuclideanSpace ℝ (Fin 3)) 0 - (x : EuclideanSpace ℝ (Fin 3)) 1) / √2) ≤
      2 * (((x : EuclideanSpace ℝ (Fin 3)) 0 + (x : EuclideanSpace ℝ (Fin 3)) 1 - 2 * (x : EuclideanSpace ℝ (Fin 3)) 2) / (√2 * √3)) ↔
      0 ≤ (x : EuclideanSpace ℝ (Fin 3)) 0 + 3 * (x : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [hl, ← mul_div_assoc, div_le_div_iff_of_pos_right hc]
    constructor <;> intro <;> linarith
  rw [i1, i2]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩
    exact ⟨c, by linarith, by linarith⟩
  · rintro ⟨c, a, b⟩
    exact ⟨⟨by linarith, by linarith⟩, c⟩

lemma ball_pre : Metric.ball (0 : H 3) 1 = e ⁻¹' Metric.ball (0 : ℂ) 1 := by
  ext x
  simp

lemma pi_sub_ψ : 0 ≤ π - ψ := by linarith [ψ_lt, Real.pi_pos]

lemma solid : solidAngle 3 Cn = (π - ψ) / (2 * π) := by
  unfold solidAngle
  rw [Cn_ball, ball_pre, e.measurePreserving.measure_preimage Ssec_meas.nullMeasurableSet,
    e.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet, vol_sec, vol_ball,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal pi_sub_ψ, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  have := Real.pi_pos
  field_simp
  ring


end OMA.X_mo_83168

open OMA.S_mo_83168 OMA.X_mo_83168 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83168.main) := by
  intro h
  obtain ⟨q, hq⟩ := h 3 (by norm_num) Cn Cn_cone
  rw [solid, div_eq_iff (by positivity)] at hq
  have hψ : 2 * ψ = ((2 - 4 * q : ℚ) : ℝ) * Real.pi := by
    push_cast
    linear_combination (-2) * hq
  have hn := niven ⟨2 - 4 * q, hψ⟩ ⟨1 / 7, by rw [cos2ψ]; norm_num⟩
  rw [cos2ψ] at hn
  norm_num at hn

