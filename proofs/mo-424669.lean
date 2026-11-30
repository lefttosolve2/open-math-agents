import OMAStatements.S_mo_424669
import Mathlib

namespace W424669
open MeasureTheory Set Real Filter Topology

noncomputable def D (l t : ℝ) : ℝ := 1 + 2 * l * Real.cos t + l^2

lemma D_ge {l : ℝ} (h0 : 0 < l) (t : ℝ) : (1 - l)^2 ≤ D l t := by
  unfold D
  nlinarith [mul_nonneg h0.le (by linarith [Real.neg_one_le_cos t] : (0:ℝ) ≤ 1 + Real.cos t)]

lemma D_pos {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (t : ℝ) : 0 < D l t :=
  lt_of_lt_of_le (pow_pos (sub_pos.2 h1) 2) (D_ge h0 t)

lemma cont_D (l : ℝ) : Continuous (D l) := by unfold D; fun_prop

noncomputable def E (l : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (Real.cos (((k:ℝ)+2)*t) + 2*l*Real.cos (((k:ℝ)+1)*t) + l^2 * Real.cos ((k:ℝ)*t)) / D l t

lemma cont_E {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (k : ℕ) : Continuous (E l k) := by
  unfold E
  exact (by fun_prop : Continuous fun t : ℝ =>
    (Real.cos (((k:ℝ)+2)*t) + 2*l*Real.cos (((k:ℝ)+1)*t) + l^2 * Real.cos ((k:ℝ)*t))).div
    (cont_D l) (fun t => (D_pos h0 h1 t).ne')

noncomputable def T (l : ℝ) (k : ℕ) : ℝ := ∫ t in (0:ℝ)..Real.pi, E l k t

lemma int_cos (k : ℕ) (hk : 1 ≤ k) : ∫ t in (0:ℝ)..Real.pi, Real.cos (k * t) = 0 := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h := intervalIntegral.mul_integral_comp_mul_left (f := Real.cos) (a := 0) (b := Real.pi)
    (c := (k:ℝ))
  have h2 : (k:ℝ) * ∫ t in (0:ℝ)..Real.pi, Real.cos (k * t) = 0 := by
    rw [h, integral_cos]; simp [Real.sin_nat_mul_pi]
  exact (mul_eq_zero.1 h2).resolve_left hk'

lemma ii_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    ∫ t in (0:ℝ)..Real.pi, (a * f t + b * g t) =
      a * (∫ t in (0:ℝ)..Real.pi, f t) + b * ∫ t in (0:ℝ)..Real.pi, g t := by
  rw [intervalIntegral.integral_add ((hf.const_mul a).intervalIntegrable _ _)
    ((hg.const_mul b).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

lemma cos_step (y t : ℝ) : Real.cos (y + t) = 2 * Real.cos t * Real.cos y - Real.cos (y - t) := by
  rw [Real.cos_add, Real.cos_sub]; ring

lemma sin_step (y t : ℝ) : Real.sin (y + t) = 2 * Real.cos t * Real.sin y - Real.sin (y - t) := by
  rw [Real.sin_add, Real.sin_sub]; ring

lemma E_rec {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (k : ℕ) (t : ℝ) :
    E l k t + l * E l (k+1) t = Real.cos (((k:ℝ)+2)*t) + l * Real.cos (((k:ℝ)+1)*t) := by
  have hD := (D_pos h0 h1 t).ne'
  have hE1 : E l (k+1) t = (Real.cos (((k:ℝ)+3)*t) + 2*l*Real.cos (((k:ℝ)+2)*t)
      + l^2*Real.cos (((k:ℝ)+1)*t)) / D l t := by
    unfold E; push_cast; ring_nf
  have e3 : Real.cos (((k:ℝ)+3)*t) = 2*Real.cos t*Real.cos (((k:ℝ)+2)*t) - Real.cos (((k:ℝ)+1)*t) := by
    have := cos_step (((k:ℝ)+2)*t) t
    rw [show ((k:ℝ)+2)*t + t = ((k:ℝ)+3)*t by ring, show ((k:ℝ)+2)*t - t = ((k:ℝ)+1)*t by ring] at this
    exact this
  have e0 : Real.cos ((k:ℝ)*t) = 2*Real.cos t*Real.cos (((k:ℝ)+1)*t) - Real.cos (((k:ℝ)+2)*t) := by
    have := cos_step (((k:ℝ)+1)*t) t
    rw [show ((k:ℝ)+1)*t + t = ((k:ℝ)+2)*t by ring, show ((k:ℝ)+1)*t - t = (k:ℝ)*t by ring] at this
    linarith
  rw [hE1, E, e3, e0, ← mul_div_assoc, ← add_div, div_eq_iff hD]
  unfold D; ring

lemma T_rec {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (k : ℕ) : T l k = -l * T l (k+1) := by
  have h := ii_add (E l k) (E l (k+1)) (cont_E h0 h1 k) (cont_E h0 h1 (k+1)) 1 l
  have h2 := ii_add (fun t => Real.cos (((k:ℝ)+2)*t)) (fun t => Real.cos (((k:ℝ)+1)*t))
    (by fun_prop) (by fun_prop) 1 l
  have e : ∀ t, 1 * E l k t + l * E l (k+1) t
      = 1 * Real.cos (((k:ℝ)+2)*t) + l * Real.cos (((k:ℝ)+1)*t) := fun t => by
    rw [one_mul, one_mul]; exact E_rec h0 h1 k t
  simp only [e] at h
  rw [h2] at h
  have i2 := int_cos (k+2) (by omega)
  have i1 := int_cos (k+1) (by omega)
  push_cast at i2 i1
  rw [i1, i2] at h
  unfold T; linarith

lemma E_bound {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (k : ℕ) (t : ℝ) :
    ‖E l k t‖ ≤ 4 / (1 - l)^2 := by
  unfold E
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (D_pos h0 h1 t)]
  apply div_le_div₀ (by norm_num) _ (pow_pos (sub_pos.2 h1) 2) (D_ge h0 t)
  have a1 := Real.cos_le_one (((k:ℝ)+2)*t)
  have a2 := Real.neg_one_le_cos (((k:ℝ)+2)*t)
  have b1 := Real.cos_le_one (((k:ℝ)+1)*t)
  have b2 := Real.neg_one_le_cos (((k:ℝ)+1)*t)
  have c1 := Real.cos_le_one ((k:ℝ)*t)
  have c2 := Real.neg_one_le_cos ((k:ℝ)*t)
  have hl2 : l^2 ≤ 1 := by nlinarith
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg h0.le (by linarith : (0:ℝ) ≤ 1 + Real.cos (((k:ℝ)+1)*t)),
      mul_nonneg (sq_nonneg l) (by linarith : (0:ℝ) ≤ 1 + Real.cos ((k:ℝ)*t))]
  · nlinarith [mul_nonneg h0.le (by linarith : (0:ℝ) ≤ 1 - Real.cos (((k:ℝ)+1)*t)),
      mul_nonneg (sq_nonneg l) (by linarith : (0:ℝ) ≤ 1 - Real.cos ((k:ℝ)*t))]

lemma T_bound {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (k : ℕ) :
    |T l k| ≤ 4 / (1 - l)^2 * Real.pi := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := Real.pi)
    (f := E l k) (C := 4 / (1 - l)^2) (fun x _ => E_bound h0 h1 k x)
  rw [sub_zero, abs_of_pos Real.pi_pos, Real.norm_eq_abs] at this
  exact this

lemma T_iter {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (j : ℕ) : ∀ k, T l k = (-l)^j * T l (k+j) := by
  induction j with
  | zero => intro k; simp
  | succ j ih =>
    intro k
    rw [ih k, T_rec h0 h1 (k+j), pow_succ, add_assoc]; ring

lemma T_zero {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (k : ℕ) : T l k = 0 := by
  have hlim : Tendsto (fun j : ℕ => l^j * (4 / (1 - l)^2 * Real.pi)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const (4 / (1 - l)^2 * Real.pi)
  have : |T l k| ≤ 0 := by
    refine ge_of_tendsto' hlim (fun j => ?_)
    rw [T_iter h0 h1 j k, abs_mul, abs_pow, abs_neg, abs_of_pos h0]
    exact mul_le_mul_of_nonneg_left (T_bound h0 h1 (k+j)) (pow_nonneg h0.le j)
  exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))

lemma ps (x y : ℝ) : Real.sin x * Real.sin y = (Real.cos (x - y) - Real.cos (x + y)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

lemma prod_id (l b u t : ℝ) :
    (Real.sin (b+u+t) + l * Real.sin (b+u)) * (Real.sin (b+t) + l * Real.sin b)
      = (1/2) * D l t * Real.cos u - (1/2) * (Real.cos (2*b+u+2*t) + 2*l*Real.cos (2*b+u+t)
          + l^2 * Real.cos (2*b+u)) := by
  have h1 := ps (b+u+t) (b+t)
  rw [show b+u+t-(b+t) = u by ring, show b+u+t+(b+t) = 2*b+u+2*t by ring] at h1
  have h2 := ps (b+u+t) b
  rw [show b+u+t-b = u+t by ring, show b+u+t+b = 2*b+u+t by ring] at h2
  have h3 := ps (b+u) (b+t)
  rw [show b+u-(b+t) = u-t by ring, show b+u+(b+t) = 2*b+u+t by ring] at h3
  have h4 := ps (b+u) b
  rw [show b+u-b = u by ring, show b+u+b = 2*b+u by ring] at h4
  have h5 : Real.cos (u+t) + Real.cos (u-t) = 2 * Real.cos u * Real.cos t := by
    rw [Real.cos_add, Real.cos_sub]; ring
  unfold D
  linear_combination h1 + l * h2 + l * h3 + l^2 * h4 + (l/2) * h5

lemma integrand_id (l t P Q b u : ℝ) (hD : D l t ≠ 0)
    (hP : Real.sin t * P = Real.sin (b+u+t) + l * Real.sin (b+u))
    (hQ : Real.sin t * Q = Real.sin (b+t) + l * Real.sin b) :
    2 * (Real.sin t)^2 / (Real.pi * D l t) * (P * Q) = (2/Real.pi) * ((1/2) * Real.cos u
      - (1/2) * ((Real.cos (2*b+u+2*t) + 2*l*Real.cos (2*b+u+t) + l^2 * Real.cos (2*b+u)) / D l t)) := by
  have h := prod_id l b u t
  rw [← hP, ← hQ] at h
  have hpi := Real.pi_pos.ne'
  calc 2 * (Real.sin t)^2 / (Real.pi * D l t) * (P * Q)
      = 2 / (Real.pi * D l t) * ((Real.sin t * P) * (Real.sin t * Q)) := by ring
    _ = _ := by rw [h]; field_simp

lemma int_final {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (j k : ℕ) (c : ℝ)
    (hc : ∫ t in (0:ℝ)..Real.pi, Real.cos ((j:ℝ) * t) = c) :
    ∫ t in (0:ℝ)..Real.pi, (2/Real.pi) * ((1/2) * Real.cos ((j:ℝ) * t) - (1/2) * E l k t)
      = c / Real.pi := by
  have h := ii_add (fun t => Real.cos ((j:ℝ) * t)) (E l k) (by fun_prop) (cont_E h0 h1 k)
    (1/2) (-(1/2))
  have hT : ∫ t in (0:ℝ)..Real.pi, E l k t = 0 := T_zero h0 h1 k
  rw [hc, hT] at h
  rw [intervalIntegral.integral_const_mul]
  have e : ∀ t, (1/2) * Real.cos ((j:ℝ) * t) - (1/2) * E l k t
      = (1/2) * Real.cos ((j:ℝ) * t) + (-(1/2)) * E l k t := fun t => by ring
  simp only [e]
  rw [h]
  have hpi := Real.pi_pos.ne'
  field_simp
  ring

lemma keyE (l t : ℝ) (p : ℕ → Polynomial ℝ) (hp0 : p 0 = 1) (hp1 : p 1 = Polynomial.X)
    (hrec : ∀ n : ℕ, p (n+2) = (Polynomial.X - Polynomial.C l) * p (n+1) - p n) (n : ℕ) :
    Real.sin t * (p n).eval (l + 2 * Real.cos t)
      = Real.sin (((n:ℝ)+1)*t) + l * Real.sin ((n:ℝ)*t) := by
  have key : ∀ n : ℕ, (Real.sin t * (p n).eval (l + 2 * Real.cos t)
      = Real.sin (((n:ℝ)+1)*t) + l * Real.sin ((n:ℝ)*t)) ∧
      (Real.sin t * (p (n+1)).eval (l + 2 * Real.cos t)
      = Real.sin (((n:ℝ)+2)*t) + l * Real.sin (((n:ℝ)+1)*t)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [hp0], ?_⟩
      simp only [hp1, Polynomial.eval_X, Nat.cast_zero, zero_add, one_mul]
      rw [Real.sin_two_mul]; ring
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨by rw [ih2]; push_cast; ring_nf, ?_⟩
      rw [hrec n]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      have e1 : Real.sin (((n:ℝ)+3)*t) = 2*Real.cos t*Real.sin (((n:ℝ)+2)*t) - Real.sin (((n:ℝ)+1)*t) := by
        have := sin_step (((n:ℝ)+2)*t) t
        rw [show ((n:ℝ)+2)*t + t = ((n:ℝ)+3)*t by ring, show ((n:ℝ)+2)*t - t = ((n:ℝ)+1)*t by ring] at this
        exact this
      have e2 : Real.sin (((n:ℝ)+2)*t) = 2*Real.cos t*Real.sin (((n:ℝ)+1)*t) - Real.sin ((n:ℝ)*t) := by
        have := sin_step (((n:ℝ)+1)*t) t
        rw [show ((n:ℝ)+1)*t + t = ((n:ℝ)+2)*t by ring, show ((n:ℝ)+1)*t - t = (n:ℝ)*t by ring] at this
        exact this
      rw [show (((n+1:ℕ):ℝ)+2)*t = ((n:ℝ)+3)*t by push_cast; ring,
        show (((n+1:ℕ):ℝ)+1)*t = ((n:ℝ)+2)*t by push_cast; ring]
      linear_combination (2 * Real.cos t) * ih2 - ih1 - e1 - l * e2
  exact (key n).1

end W424669

open MeasureTheory Set W424669

theorem OMA.solution : type_of% @OMA.S_mo_424669.main := by
  intro l h0 h1 p hp0 hp1 hrec
  have hg : Measurable (fun t : ℝ => l + 2 * Real.cos t) := by fun_prop
  have hDp : ∀ t, 0 < D l t := D_pos h0 h1
  have hρ_nonneg : ∀ t : ℝ, 0 ≤ 2 * (Real.sin t)^2 / (Real.pi * D l t) := fun t =>
    div_nonneg (by positivity) (mul_pos Real.pi_pos (hDp t)).le
  have hρ_cont : Continuous (fun t : ℝ => 2 * (Real.sin t)^2 / (Real.pi * D l t)) :=
    (by fun_prop : Continuous fun t : ℝ => 2 * (Real.sin t)^2).div
      (continuous_const.mul (cont_D l)) (fun t => (mul_pos Real.pi_pos (hDp t)).ne')
  have hint : ∀ f : ℝ → ℝ, Continuous f → ∫ x, f x ∂(OMA.S_mo_424669.mu l)
      = ∫ t in (0:ℝ)..Real.pi, 2 * (Real.sin t)^2 / (Real.pi * D l t) * f (l + 2 * Real.cos t) := by
    intro f hf
    unfold OMA.S_mo_424669.mu
    rw [integral_map hg.aemeasurable hf.aestronglyMeasurable]
    change ∫ x, f (l + 2 * Real.cos x) ∂((volume.restrict (Icc 0 Real.pi)).withDensity
      fun t => ENNReal.ofReal (2 * Real.sin t ^ 2 / (Real.pi * D l t))) = _
    rw [integral_withDensity_eq_integral_toReal_smul (hρ_cont.measurable.ennreal_ofReal)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards with t
    change (ENNReal.ofReal (2 * (Real.sin t)^2 / (Real.pi * D l t))).toReal • _ = _
    rw [ENNReal.toReal_ofReal (hρ_nonneg t), smul_eq_mul]
  have hprob : IsProbabilityMeasure (OMA.S_mo_424669.mu l) := by
    have h := hint (fun _ => (1:ℝ)) continuous_const
    have hpt : ∀ t : ℝ, 2 * (Real.sin t)^2 / (Real.pi * D l t) * 1
        = (2/Real.pi) * ((1/2) * Real.cos (((0:ℕ):ℝ) * t) - (1/2) * E l 0 t) := by
      intro t
      have := integrand_id l t 1 1 0 0 (hDp t).ne' (by simp) (by simp)
      rw [mul_one] at this
      rw [this]; unfold E; push_cast; ring_nf
    simp only [hpt] at h
    rw [int_final h0 h1 0 0 Real.pi (by simp)] at h
    rw [div_self Real.pi_pos.ne'] at h
    simp only [integral_const, smul_eq_mul, mul_one] at h
    constructor
    rw [Measure.real] at h
    exact (ENNReal.toReal_eq_one_iff _).1 h
  refine ⟨hprob, fun n => ?_, ?_⟩
  · have hc : Continuous (fun x : ℝ => (p n).eval x) := (p n).continuous
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := l - 2) (b := l + 2)).exists_bound_of_continuousOn
      hc.continuousOn
    refine MemLp.of_bound hc.aestronglyMeasurable C ?_
    rw [OMA.S_mo_424669.mu, ae_map_iff hg.aemeasurable
      (measurableSet_le hc.norm.measurable measurable_const)]
    exact Filter.Eventually.of_forall (fun t => hC _
      ⟨by linarith [Real.neg_one_le_cos t], by linarith [Real.cos_le_one t]⟩)
  · have main : ∀ m d : ℕ, ∫ x, (p (m+d+1)).eval x * (p m).eval x ∂(OMA.S_mo_424669.mu l) = 0 := by
      intro m d
      have hc : Continuous (fun x : ℝ => (p (m+d+1)).eval x * (p m).eval x) :=
        (p (m+d+1)).continuous.mul (p m).continuous
      rw [hint _ hc]
      have hpt : ∀ t : ℝ, 2 * (Real.sin t)^2 / (Real.pi * D l t) *
          ((p (m+d+1)).eval (l + 2 * Real.cos t) * (p m).eval (l + 2 * Real.cos t))
          = (2/Real.pi) * ((1/2) * Real.cos (((d+1:ℕ):ℝ) * t) - (1/2) * E l (2*m+d+1) t) := by
        intro t
        have := integrand_id l t ((p (m+d+1)).eval (l + 2 * Real.cos t))
          ((p m).eval (l + 2 * Real.cos t)) ((m:ℝ)*t) (((d:ℝ)+1)*t) (hDp t).ne'
          (by rw [keyE l t p hp0 hp1 hrec]; push_cast; ring_nf)
          (by rw [keyE l t p hp0 hp1 hrec]; ring_nf)
        rw [this]; unfold E; push_cast; ring_nf
      simp only [hpt]
      rw [int_final h0 h1 (d+1) (2*m+d+1) 0 (int_cos (d+1) (by omega))]
      simp
    intro n m hnm
    rcases lt_or_gt_of_ne hnm with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      exact (integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)).trans (main n d)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      exact main m d
