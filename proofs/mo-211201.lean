import OMAStatements.S_mo_211201
import Mathlib

open MeasureTheory Filter Topology Real Complex Set

namespace OMA.MO211201

noncomputable def hh (t : ℝ) : ℝ := (√(1 - t ^ 2))⁻¹

lemma cos_image : Real.cos '' Ioo 0 π = Ioo (-1) 1 := by
  ext t; constructor
  · rintro ⟨θ, ⟨h0, hπ⟩, rfl⟩
    constructor
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
      simpa using this
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0
      simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨Real.arccos t, ⟨Real.arccos_pos.mpr h2, Real.arccos_lt_pi.mpr h1⟩, ?_⟩
    exact Real.cos_arccos h1.le h2.le

lemma key_eq (θ : ℝ) (hθ : θ ∈ Ioo 0 π) : |(-Real.sin θ)| * hh (Real.cos θ) = 1 := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  unfold hh
  rw [abs_neg, abs_of_pos hs, ← Real.sin_sq, Real.sqrt_sq hs.le, mul_inv_cancel₀ hs.ne']

lemma deriv_cos (θ : ℝ) : HasDerivWithinAt Real.cos (-Real.sin θ) (Ioo 0 π) θ :=
  (Real.hasDerivAt_cos θ).hasDerivWithinAt

lemma injOn_cos : InjOn Real.cos (Ioo 0 π) :=
  Real.injOn_cos.mono Ioo_subset_Icc_self

lemma hh_integrableOn : IntegrableOn (fun t => ((hh t : ℝ) : ℂ)) (Ioo (-1) 1) := by
  rw [← cos_image, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun θ _ => deriv_cos θ) injOn_cos]
  have : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Ioo 0 π) := integrableOn_const (by simp)
  refine this.congr_fun (fun θ hθ => ?_) measurableSet_Ioo
  simp only [Complex.real_smul]
  rw [← Complex.ofReal_mul, key_eq θ hθ, Complex.ofReal_one]

lemma subst (μ : ℝ) : ∫ θ in Ioo 0 π, Complex.exp (μ * Real.cos θ * I) =
    ∫ t in Ioo (-1 : ℝ) 1, Complex.exp (μ * (t : ℂ) * I) * ((hh t : ℝ) : ℂ) := by
  rw [← cos_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ => deriv_cos θ) injOn_cos]
  refine setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  simp only [Complex.real_smul]
  rw [mul_left_comm, show ((|(-Real.sin θ)| : ℝ) : ℂ) * ((hh (Real.cos θ) : ℝ) : ℂ) = 1 by
    rw [← Complex.ofReal_mul, key_eq θ hθ, Complex.ofReal_one], mul_one]

lemma rl : Tendsto (fun μ : ℝ => ∫ t in Ioo (-1 : ℝ) 1, Complex.exp (μ * (t : ℂ) * I) * ((hh t : ℝ) : ℂ))
    atTop (𝓝 0) := by
  set F : ℝ → ℂ := (Ioo (-1 : ℝ) 1).indicator (fun t => ((hh t : ℝ) : ℂ))
  have hR := tendsto_integral_exp_inner_smul_cocompact F
  have hc : Tendsto (fun μ : ℝ => -μ / (2 * π)) atTop (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    refine Tendsto.mono_right ?_ le_sup_left
    have : Tendsto (fun μ : ℝ => μ / (2 * π)) atTop atTop :=
      tendsto_id.atTop_div_const (by positivity)
    exact (tendsto_neg_atTop_atBot.comp this).congr (fun μ => by simp [neg_div])
  refine (hR.comp hc).congr (fun μ => ?_)
  simp only [Function.comp_apply, F]
  rw [← integral_indicator measurableSet_Ioo]
  congr 1; ext t
  by_cases ht : t ∈ Ioo (-1 : ℝ) 1
  · simp only [indicator_of_mem ht, Real.fourierChar_apply, Circle.smul_def]
    rw [smul_eq_mul]
    congr 1
    congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    field_simp
  · simp [indicator_of_notMem ht]

lemma J_half (μ : ℝ) : ∫ θ in (0:ℝ)..π, Complex.exp (μ * Real.cos θ * I) =
    ∫ θ in Ioo 0 π, Complex.exp (μ * Real.cos θ * I) := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]

lemma J_full (μ : ℝ) : ∫ θ in (0:ℝ)..2 * π, Complex.exp (μ * Real.cos θ * I) =
    2 * ∫ θ in (0:ℝ)..π, Complex.exp (μ * Real.cos θ * I) := by
  have hc : Continuous (fun θ : ℝ => Complex.exp (μ * Real.cos θ * I)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h2 : ∫ θ in π..2 * π, Complex.exp (μ * Real.cos θ * I) =
      ∫ θ in (0:ℝ)..π, Complex.exp (μ * Real.cos θ * I) := by
    have := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ => Complex.exp (μ * Real.cos θ * I)) (a := 0) (b := π) (2 * π)
    simp only [Real.cos_two_pi_sub] at this
    rw [show 2 * π - π = π by ring, show 2 * π - 0 = 2 * π by ring] at this
    rw [this]
  rw [h2]; ring

lemma J_tendsto : Tendsto (fun μ : ℝ => ∫ θ in (0:ℝ)..2 * π, Complex.exp (μ * Real.cos θ * I))
    atTop (𝓝 0) := by
  have := rl.const_mul (2 : ℂ)
  rw [mul_zero] at this
  refine this.congr (fun μ => ?_)
  rw [J_full, J_half, subst]

lemma rot (a b lam : ℝ) (hz : ((a : ℂ) + b * I) ≠ 0) :
    ∫ θ in (0:ℝ)..2 * π, Complex.exp ((lam * (a * Real.cos θ + b * Real.sin θ) : ℝ) * I) =
    ∫ θ in (0:ℝ)..2 * π, Complex.exp (((lam * ‖(a : ℂ) + b * I‖ : ℝ) : ℂ) * Real.cos θ * I) := by
  set z : ℂ := (a : ℂ) + b * I with hzdef
  set φ := Complex.arg z
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hca : Real.cos φ * ‖z‖ = a := by
    rw [Complex.cos_arg hz]; field_simp; simp [z]
  have hsb : Real.sin φ * ‖z‖ = b := by
    rw [Complex.sin_arg]; field_simp; simp [z]
  set g : ℝ → ℂ := fun x : ℝ => Complex.exp (((lam * ‖z‖ : ℝ) : ℂ) * Real.cos x * I) with hg
  have e1 : ∀ θ : ℝ, Complex.exp ((lam * (a * Real.cos θ + b * Real.sin θ) : ℝ) * I) =
      g (θ - φ) := by
    intro θ
    simp only [hg]
    congr 1
    rw [Real.cos_sub, ← hca, ← hsb]
    push_cast; ring
  have e2 : ∫ θ in (0:ℝ)..2 * π, Complex.exp ((lam * (a * Real.cos θ + b * Real.sin θ) : ℝ) * I)
      = ∫ θ in (0:ℝ)..2 * π, g (θ - φ) := intervalIntegral.integral_congr (fun θ _ => e1 θ)
  rw [e2, intervalIntegral.integral_comp_sub_right g φ]
  have hp : Function.Periodic g (2 * π) := by
    intro x; simp only [hg]; rw [Real.cos_add_two_pi]
  have := hp.intervalIntegral_add_eq (-φ) 0
  rw [show (0:ℝ) - φ = -φ by ring, show 2 * π - φ = -φ + 2 * π by ring, this, zero_add]

open UnitAddTorus

noncomputable def γ (c : Fin 2 → ℝ) (R θ : ℝ) : UnitAddTorus (Fin 2) :=
  fun i => (((c i + R * ![Real.cos θ, Real.sin θ] i : ℝ)) : UnitAddCircle)

lemma γ_cont (c : Fin 2 → ℝ) (R : ℝ) : Continuous (γ c R) := by
  unfold γ
  refine continuous_pi (fun i => ?_)
  refine (AddCircle.continuous_mk' (1 : ℝ)).comp ?_
  fin_cases i <;> simp <;> fun_prop

noncomputable def avg (c : Fin 2 → ℝ) (R : ℝ) (g : C(UnitAddTorus (Fin 2), ℂ)) : ℂ :=
  (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, g (γ c R θ)

lemma mF_eval (n : Fin 2 → ℤ) (c : Fin 2 → ℝ) (R θ : ℝ) : mFourier n (γ c R θ) =
    Complex.exp (2 * π * I * (n 0 * c 0 + n 1 * c 1)) *
    Complex.exp (((2 * π * R) * ((n 0 : ℝ) * Real.cos θ + (n 1 : ℝ) * Real.sin θ) : ℝ) * I) := by
  show (∏ i : Fin 2, fourier (n i) (γ c R θ i)) = _
  rw [Fin.prod_univ_two]
  simp only [γ, fourier_coe_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma avg_mF_ne (n : Fin 2 → ℤ) (hn : n ≠ 0) (c : Fin 2 → ℝ) :
    Tendsto (fun R => avg c R (mFourier n)) atTop (𝓝 0) := by
  have hz : (((n 0 : ℝ)) : ℂ) + ((n 1 : ℝ) : ℂ) * I ≠ 0 := by
    intro h
    apply hn
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp at h0 h1
    ext i; fin_cases i <;> simp [h0, h1]
  have hr : 0 < ‖(((n 0 : ℝ)) : ℂ) + ((n 1 : ℝ) : ℂ) * I‖ := norm_pos_iff.mpr hz
  have ht : Tendsto (fun R : ℝ => 2 * π * R * ‖(((n 0 : ℝ)) : ℂ) + ((n 1 : ℝ) : ℂ) * I‖)
      atTop atTop :=
    Tendsto.atTop_mul_const hr (tendsto_id.const_mul_atTop (by positivity))
  have := ((J_tendsto.comp ht).const_mul (Complex.exp (2 * π * I * (n 0 * c 0 + n 1 * c 1)))).const_mul
    ((2 * π : ℂ)⁻¹)
  rw [mul_zero, mul_zero] at this
  refine this.congr (fun R => ?_)
  simp only [Function.comp_apply, avg, mF_eval]
  rw [intervalIntegral.integral_const_mul, rot _ _ _ hz]
  push_cast
  ring

lemma avg_mF_zero (c : Fin 2 → ℝ) (R : ℝ) : avg c R (mFourier 0) = 1 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [avg, mFourier_zero, ContinuousMap.one_apply, intervalIntegral.integral_const,
    sub_zero, Complex.real_smul, mul_one]
  push_cast
  field_simp

lemma int_mF (n : Fin 2 → ℤ) :
    ∫ x : UnitAddTorus (Fin 2), mFourier n x = if n = 0 then 1 else 0 := by
  have : ∫ x : UnitAddTorus (Fin 2), mFourier n x =
      ∏ i : Fin 2, ∫ y : UnitAddCircle, fourier (n i) y :=
    integral_fintype_prod_volume_eq_prod (fun i y => fourier (n i) y)
  rw [this]
  split_ifs with h
  · subst h
    simp [Measure.real, AddCircle.measure_univ]
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      exact Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hi one_pos)

lemma cont_integrable (g : C(UnitAddTorus (Fin 2), ℂ)) : Integrable (fun x => g x) :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma cont_ii (g : C(UnitAddTorus (Fin 2), ℂ)) (c : Fin 2 → ℝ) (R : ℝ) :
    IntervalIntegrable (fun θ => g (γ c R θ)) volume 0 (2 * π) :=
  (g.continuous.comp (γ_cont c R)).intervalIntegrable _ _

lemma span_tendsto (c : Fin 2 → ℝ) (P : C(UnitAddTorus (Fin 2), ℂ))
    (hP : P ∈ Submodule.span ℂ (Set.range (mFourier (d := Fin 2)))) :
    Tendsto (fun R => avg c R P) atTop (𝓝 (∫ x, P x)) := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    rw [int_mF]
    split_ifs with h
    · subst h; simp only [avg_mF_zero]; exact tendsto_const_nhds
    · exact avg_mF_ne n h c
  | zero => simp [avg]
  | add x y _ _ hx hy =>
    have e1 : ∀ R, avg c R (x + y) = avg c R x + avg c R y := by
      intro R
      simp only [avg, ContinuousMap.add_apply]
      rw [intervalIntegral.integral_add (cont_ii x c R) (cont_ii y c R)]
      ring
    have e2 : ∫ a, (x + y) a = (∫ a, x a) + ∫ a, y a := by
      simp only [ContinuousMap.add_apply]
      exact integral_add (cont_integrable x) (cont_integrable y)
    rw [e2]
    exact (hx.add hy).congr (fun R => (e1 R).symm)
  | smul a x _ hx =>
    have e1 : ∀ R, avg c R (a • x) = a * avg c R x := by
      intro R
      simp only [avg, ContinuousMap.smul_apply, smul_eq_mul]
      rw [intervalIntegral.integral_const_mul]
      ring
    have e2 : ∫ b, (a • x) b = a * ∫ b, x b := by
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      exact integral_const_mul a _
    rw [e2]
    exact (hx.const_mul a).congr (fun R => (e1 R).symm)

lemma main_C (c : Fin 2 → ℝ) (g : C(UnitAddTorus (Fin 2), ℂ)) :
    Tendsto (fun R => avg c R g) atTop (𝓝 (∫ x, g x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hg : g ∈ closure ((Submodule.span ℂ (Set.range (mFourier (d := Fin 2))) :
      Set C(UnitAddTorus (Fin 2), ℂ))) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]
    trivial
  obtain ⟨P, hP, hdist⟩ := Metric.mem_closure_iff.mp hg (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (span_tendsto c P hP) (ε / 3) (by positivity)
  refine ⟨N, fun R hR => ?_⟩
  have hpt : ∀ y, ‖g y - P y‖ ≤ dist g P := fun y => by
    rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist y
  have h1 : ‖avg c R g - avg c R P‖ ≤ dist g P := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 2 * π) (f := fun θ => g (γ c R θ) - P (γ c R θ)) (C := dist g P)
      (fun θ _ => hpt _)
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    rw [sub_zero, abs_of_pos h2pi] at hb
    calc ‖avg c R g - avg c R P‖
        = (2 * π)⁻¹ * ‖∫ θ in (0:ℝ)..2 * π, g (γ c R θ) - P (γ c R θ)‖ := by
          simp only [avg]
          rw [← mul_sub, ← intervalIntegral.integral_sub (cont_ii g c R) (cont_ii P c R),
            norm_mul]
          congr 1
          simp [abs_of_pos Real.pi_pos]
      _ ≤ (2 * π)⁻¹ * (dist g P * (2 * π)) := by gcongr
      _ = dist g P := by field_simp
  have h2 : ‖(∫ x, g x) - ∫ x, P x‖ ≤ dist g P := by
    rw [← integral_sub (cont_integrable g) (cont_integrable P)]
    have := norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus (Fin 2))))
      (f := fun x => g x - P x) (C := dist g P) (Eventually.of_forall hpt)
    have hu : (volume : Measure (UnitAddTorus (Fin 2))).real univ = 1 := by
      rw [Measure.real, volume_pi, Measure.pi_univ]
      simp [AddCircle.measure_univ]
    rwa [hu, mul_one] at this
  have h3 := hN R hR
  rw [dist_eq_norm] at h3 ⊢
  calc ‖avg c R g - ∫ x, g x‖
      = ‖(avg c R g - avg c R P) + (avg c R P - ∫ x, P x) + ((∫ x, P x) - ∫ x, g x)‖ := by
        congr 1; ring
    _ ≤ ‖avg c R g - avg c R P‖ + ‖avg c R P - ∫ x, P x‖ + ‖(∫ x, P x) - ∫ x, g x‖ :=
        norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [norm_sub_rev (∫ x, P x)]
        have := h1.trans hdist.le
        have := h2.trans hdist.le
        linarith
    _ = ε := by ring

end OMA.MO211201

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_211201.main := by
  intro f hf c
  let g : C(UnitAddTorus (Fin 2), ℂ) := ⟨fun x => ((f x : ℝ) : ℂ), by fun_prop⟩
  have h := OMA.MO211201.main_C c g
  have e1 : ∀ R : ℝ, OMA.MO211201.avg c R g = (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f (fun i => ((c i + R * ![Real.cos θ, Real.sin θ] i : ℝ) : UnitAddCircle)) : ℝ) : ℂ) := by
    intro R
    simp only [OMA.MO211201.avg, g, ContinuousMap.coe_mk]
    unfold OMA.MO211201.γ
    rw [intervalIntegral.integral_ofReal]
    push_cast
    ring
  have e2 : ∫ x, g x = ((∫ x, f x : ℝ) : ℂ) := by
    simp only [g, ContinuousMap.coe_mk]
    exact integral_ofReal
  rw [show (fun R => OMA.MO211201.avg c R g) = _ from funext e1, e2] at h
  have h3 := (Complex.continuous_re.tendsto _).comp h
  simp only [Function.comp_def, Complex.ofReal_re] at h3
  exact h3
