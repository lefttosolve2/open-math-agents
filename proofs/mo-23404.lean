import OMAStatements.S_mo_23404

/-! Upper bound via Cauchy–Schwarz, following Willie Wong, https://mathoverflow.net/a/23715 -/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_23404

lemma unif_int_pow (n : ℕ) : Integrable (fun x : ℝ => x ^ n) uniform := by
  unfold uniform
  refine Integrable.smul_measure ?_ (by simp)
  exact (continuous_pow n).integrableOn_Ioc

lemma unif_integral_id : ∫ x, x ∂uniform = 0 := by
  unfold uniform
  rw [integral_smul_measure, ← intervalIntegral.integral_of_le (by norm_num)]
  simp

lemma unif_integral_sq : ∫ x, x ^ 2 ∂uniform = 1 / 3 := by
  unfold uniform
  rw [integral_smul_measure, ← intervalIntegral.integral_of_le (by norm_num)]
  simp [integral_pow]
  norm_num

lemma comp_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → ℝ}
    (h : MeasurePreserving V μ uniform) (n : ℕ) : Integrable (fun w => V w ^ n) μ :=
  h.integrable_comp_of_integrable (g := fun x : ℝ => x ^ n) (unif_int_pow n)

lemma comp_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → ℝ}
    (h : MeasurePreserving V μ uniform) (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ w, g (V w) ∂μ = ∫ x, g x ∂uniform := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]

lemma norm_sq_diff {k m : ℕ} (known : Fin k → ℝ) (target : Fin m → ℝ) (u : Fin m → ℝ) :
  ‖differences known target u‖ ^ 2 = (∑ j, known j ^ 2) + ∑ i, (target i - u i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  simp [differences]

lemma cs_diff {k m : ℕ} (known : Fin k → ℝ) (target : Fin m → ℝ) (u : Fin m → ℝ) :
  (∑ j, known j ^ 2) + ∑ i, target i * (target i - u i) ≤ ‖differences known target 0‖ * ‖differences known target u‖ := by
  have := real_inner_le_norm (differences known target 0) (differences known target u)
  refine le_trans (le_of_eq ?_) this
  simp [differences, PiLp.inner_apply, Fintype.sum_sum_type, sq]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma int_sq_sub {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → ℝ}
    (h : MeasurePreserving V μ uniform) (t : ℝ) :
    Integrable (fun w => (t - V w) ^ 2) μ ∧ ∫ w, (t - V w) ^ 2 ∂μ = t ^ 2 + 1 / 3 ∧
    Integrable (fun w => t * (t - V w)) μ ∧ ∫ w, t * (t - V w) ∂μ = t ^ 2 := by
  have h1 := comp_int h 1
  have h2 := comp_int h 2
  simp only [pow_one] at h1
  have e1 : ∫ w, V w ∂μ = 0 := by
    exact (comp_integral h id continuous_id).trans unif_integral_id
  have e2 : ∫ w, V w ^ 2 ∂μ = 1 / 3 := by
    exact (comp_integral h (fun x => x ^ 2) (continuous_pow 2)).trans unif_integral_sq
  have hA : (fun w => (t - V w) ^ 2) = fun w => (t ^ 2 - (2 * t) * V w) + V w ^ 2 := by
    funext w; ring
  have hB : (fun w => t * (t - V w)) = fun w => t ^ 2 - t * V w := by
    funext w; ring
  have iA : Integrable (fun w => (t ^ 2 - (2 * t) * V w) + V w ^ 2) μ :=
    ((integrable_const _).sub (h1.const_mul _)).add h2
  have iB : Integrable (fun w => t ^ 2 - t * V w) μ := (integrable_const _).sub (h1.const_mul _)
  refine ⟨hA ▸ iA, ?_, hB ▸ iB, ?_⟩
  · rw [hA, integral_add (f := fun w => t ^ 2 - (2 * t) * V w) (g := fun w => V w ^ 2)
      ((integrable_const _).sub (h1.const_mul _)) h2,
      integral_sub (f := fun _ => t ^ 2) (g := fun w => (2 * t) * V w)
      (integrable_const _) (h1.const_mul _), integral_const_mul, e1, e2]
    simp
  · rw [hB, integral_sub (f := fun _ => t ^ 2) (g := fun w => t * V w)
      (integrable_const _) (h1.const_mul _), integral_const_mul, e1]
    simp

end OMA.S_mo_23404

theorem OMA.solution : type_of% @OMA.S_mo_23404.main := by
  intro Ω _ μ _ k m known target U hU
  open OMA.S_mo_23404 in
  set c := ∑ j, known j ^ 2 with hc
  set T := ∑ i, target i ^ 2 with hT
  have hc0 : 0 ≤ c := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have h0 : ‖OMA.S_mo_23404.differences known target 0‖ ^ 2 = c + T := by
    rw [OMA.S_mo_23404.norm_sq_diff]; simp [hc, hT]
  have hS := fun i => OMA.S_mo_23404.int_sq_sub (hU i) (target i)
  set Q : Ω → ℝ := fun w => ∑ i, (target i - U w i) ^ 2 with hQ
  have iQ : Integrable Q μ := integrable_finset_sum _ (fun i _ => (hS i).1)
  have eQ : ∫ w, Q w ∂μ = T + m / 3 := by
    rw [hQ, integral_finset_sum _ (fun i _ => (hS i).1)]
    simp only [(hS _).2.1, Finset.sum_add_distrib, hT]
    simp; ring
  set N : Ω → ℝ := fun w => ‖OMA.S_mo_23404.differences known target (U w)‖ with hN
  have hN2 : ∀ w, N w ^ 2 = c + Q w := fun w => OMA.S_mo_23404.norm_sq_diff _ _ _
  have hN0 : ∀ w, 0 ≤ N w := fun w => norm_nonneg _
  have hNsq : N = fun w => √(c + Q w) := by
    funext w; rw [← hN2, Real.sqrt_sq (hN0 w)]
  have iCQ : Integrable (fun w => c + Q w) μ := (integrable_const c).add iQ
  have iN : Integrable N μ := by
    refine Integrable.mono' (g := fun w => (1 + (c + Q w)) / 2)
      (((integrable_const 1).add iCQ).div_const 2) ?_ ?_
    · rw [hNsq]
      exact Real.continuous_sqrt.comp_aestronglyMeasurable iCQ.aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hN0 w), ← hN2]
      nlinarith [sq_nonneg (N w - 1)]
  have eCQ : ∫ w, (c + Q w) ∂μ = c + T + m / 3 := by
    rw [integral_add (integrable_const c) iQ, eQ]; simp; ring
  have hE0 : 0 ≤ ∫ w, N w ∂μ := integral_nonneg hN0
  constructor
  · -- lower bound
    set a := ‖OMA.S_mo_23404.differences known target 0‖
    have ha0 : 0 ≤ a := norm_nonneg _
    have iL : Integrable (fun w => c + ∑ i, target i * (target i - U w i)) μ :=
      (integrable_const c).add (integrable_finset_sum _ (fun i _ => (hS i).2.2.1))
    have eL : ∫ w, (c + ∑ i, target i * (target i - U w i)) ∂μ = c + T := by
      rw [integral_add (integrable_const c) (integrable_finset_sum _ (fun i _ => (hS i).2.2.1)),
        integral_finset_sum _ (fun i _ => (hS i).2.2.1)]
      simp only [(hS _).2.2.2, hT]; simp
    have hle : ∫ w, (c + ∑ i, target i * (target i - U w i)) ∂μ ≤ ∫ w, a * N w ∂μ :=
      integral_mono iL (iN.const_mul a) (fun w => OMA.S_mo_23404.cs_diff known target (U w))
    rw [eL, integral_const_mul, ← h0] at hle
    rcases ha0.lt_or_eq with hpos | hz
    · nlinarith
    · rw [← hz]; exact hE0
  · -- upper bound
    set a := √(‖OMA.S_mo_23404.differences known target 0‖ ^ 2 + (m : ℝ) / 3)
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hm0 : (0:ℝ) ≤ m / 3 := by positivity
    have ha2 : a ^ 2 = c + T + m / 3 := by
      rw [Real.sq_sqrt (by positivity), h0]
    rcases ha0.lt_or_eq with hpos | hz
    · have hle : ∫ w, 2 * a * N w ∂μ ≤ ∫ w, ((c + Q w) + a ^ 2) ∂μ := by
        refine integral_mono (iN.const_mul _) (iCQ.add (integrable_const _)) (fun w => ?_)
        simp only
        rw [← hN2]; nlinarith [sq_nonneg (N w - a)]
      rw [integral_const_mul, integral_add iCQ (integrable_const _), eCQ] at hle
      simp at hle
      nlinarith
    · have hm : (m : ℝ) = 0 := by nlinarith
      have hm' : m = 0 := by exact_mod_cast hm
      have hc' : c = 0 := by nlinarith
      have : ∀ w, N w = 0 := by
        intro w
        have := hN2 w
        subst hm'
        simp [hQ, hc'] at this
        exact this
      have hN' : N = fun _ => 0 := funext this
      rw [← hz, hN']; simp
