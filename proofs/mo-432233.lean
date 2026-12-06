import OMAStatements.S_mo_432233

open MeasureTheory
open scoped ContDiff

namespace OMA.S_mo_432233

section Positive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [BorelSpace E]
  [IsFiniteMeasureOnCompacts (volume : Measure E)] [SFinite (volume : Measure E)]

private def flowHomeomorph (b : E → E) (X : ℝ → E → E)
    (hX : IsFlow b X) : (ℝ × E) ≃ₜ (ℝ × E) where
  toFun p := (p.1, X p.1 p.2)
  invFun p := (p.1, X (-p.1) p.2)
  left_inv p := by
    change (p.1, X (-p.1) (X p.1 p.2)) = p
    rw [← hX.2.2.1, neg_add_cancel, hX.2.1]
  right_inv p := by
    change (p.1, X p.1 (X (-p.1) p.2)) = p
    rw [← hX.2.2.1, add_neg_cancel, hX.2.1]
  continuous_toFun := continuous_fst.prodMk hX.1
  continuous_invFun := continuous_fst.prodMk
    (hX.1.comp (continuous_fst.neg.prodMk continuous_snd))

theorem weak_plus (b : E → E) (X : ℝ → E → E) (hb : Continuous b)
    (hX : IsFlow b X) : weakSign 1 b X := by
  intro φ hφ
  let F := flowHomeomorph b X hX
  let D : ℝ × E → ℝ := fun p => fderiv ℝ φ p (1, b p.2)
  have hD : Continuous D := (hφ.1.continuous_fderiv (by simp)).clm_apply
    (continuous_const.prodMk (hb.comp continuous_snd))
  have hDc : HasCompactSupport D := (hφ.2.1.fderiv ℝ).mono (by
    intro p hp
    simp only [Function.mem_support] at hp ⊢
    intro hz
    exact hp (by simp [D, hz]))
  let J : ℝ × E → ℝ := D ∘ F
  let U : ℝ × E → ℝ := φ ∘ F
  have hJ : Integrable J ((volume : Measure ℝ).prod (volume : Measure E)) :=
    (hD.comp F.continuous).integrable_of_hasCompactSupport (hDc.comp_homeomorph F)
  have hU : Integrable U ((volume : Measure ℝ).prod (volume : Measure E)) :=
    (hφ.1.continuous.comp F.continuous).integrable_of_hasCompactSupport
      (hφ.2.1.comp_homeomorph F)
  have test_eq (t : ℝ) (x : E) : timeTest φ t x + 1 * transportTest b φ t x = D (t,x) := by
    rw [one_mul, timeTest, transportTest, ← map_add]
    simp [D]
  calc
    _ = ∫ t : ℝ, ∫ x : E, J (t,x) := by
      apply integral_congr_ae
      filter_upwards with t
      simp_rw [test_eq]
      have ht : Continuous (X t) := hX.1.comp (continuous_const.prodMk continuous_id)
      have hDt : Continuous (fun x : E => D (t,x)) :=
        hD.comp (continuous_const.prodMk continuous_id)
      exact integral_map ht.measurable.aemeasurable hDt.aestronglyMeasurable
    _ = ∫ x : E, ∫ t : ℝ, J (t,x) := integral_integral_swap hJ
    _ = ∫ _ : E, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [hJ.prod_left_ae, hU.prod_left_ae] with x hJx hUx
      apply integral_eq_zero_of_hasDerivAt_of_integrable _ hJx hUx
      intro t
      have hPath := (hasDerivAt_id t).prodMk (hX.2.2.2 t x)
      have hDiff := (hφ.1.differentiable (by simp) (t, X t x)).hasFDerivAt
      exact hDiff.comp_hasDerivAt t hPath
    _ = 0 := integral_zero _ _

end Positive

section Dilation

open MeasureTheory Set
open scoped ContDiff

private noncomputable def dilation (t x : ℝ) : ℝ := Real.exp t * x

private lemma dilation_flow : IsFlow (id : ℝ → ℝ) dilation := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Real.continuous_exp.comp continuous_fst).mul continuous_snd
  · intro x
    simp [dilation]
  · intro s t x
    simp [dilation, Real.exp_add, mul_assoc]
  · intro t x
    simpa [dilation] using (Real.hasDerivAt_exp t).mul_const x

private lemma dilation_map (t : ℝ) :
    Measure.map (dilation t) volume = ENNReal.ofReal (Real.exp (-t)) • volume := by
  rw [show dilation t = (Real.exp t * ·) from rfl,
    Real.map_volume_mul_left (Real.exp_ne_zero t), ← Real.exp_neg, abs_of_pos (Real.exp_pos _)]

private noncomputable def timeBump : ContDiffBump (2 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
private noncomputable def spaceBump : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

private noncomputable def dilationTest (p : ℝ × ℝ) : ℝ := timeBump p.1 * spaceBump p.2

private lemma dilation_support :
    Function.support dilationTest ⊆
      Metric.ball (2 : ℝ) timeBump.rOut ×ˢ Metric.ball (0 : ℝ) spaceBump.rOut := by
  intro p hp
  have hh : timeBump p.1 * spaceBump p.2 ≠ 0 := hp
  rw [← timeBump.support_eq, ← spaceBump.support_eq]
  exact ⟨fun h => hh (by rw [h, zero_mul]), fun h => hh (by rw [h, mul_zero])⟩

private lemma dilation_isTest : IsTest dilationTest := by
  have hK := (isCompact_closedBall (2 : ℝ) timeBump.rOut).prod
    (isCompact_closedBall (0 : ℝ) spaceBump.rOut)
  have hsub : tsupport dilationTest ⊆
      Metric.closedBall (2 : ℝ) timeBump.rOut ×ˢ Metric.closedBall (0 : ℝ) spaceBump.rOut :=
    closure_minimal (dilation_support.trans
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)) hK.isClosed
  refine ⟨(timeBump.contDiff.comp contDiff_fst).mul (spaceBump.contDiff.comp contDiff_snd),
    hK.of_isClosed_subset isClosed_closure hsub, ?_⟩
  intro p hp
  have hx := (hsub hp).1
  change dist p.1 (2 : ℝ) ≤ 1 at hx
  rw [Real.dist_eq] at hx
  change 0 < p.1
  linarith [(abs_le.mp hx).1]

private lemma dilation_deriv (t x : ℝ) :
    timeTest dilationTest t x = deriv timeBump t * spaceBump x ∧
    transportTest (id : ℝ → ℝ) dilationTest t x = timeBump t * (x * deriv spaceBump x) := by
  have hηc : ContDiff ℝ 1 timeBump := timeBump.contDiff
  have hψc : ContDiff ℝ 1 spaceBump := spaceBump.contDiff
  have hη := (hηc.differentiable_one t).hasDerivAt
  have hψ := (hψc.differentiable_one x).hasDerivAt
  have hη' := hη.hasFDerivAt.comp (t,x) (hasFDerivAt_fst (𝕜 := ℝ) (p := (t,x)))
  have hψ' := hψ.hasFDerivAt.comp (t,x) (hasFDerivAt_snd (𝕜 := ℝ) (p := (t,x)))
  have hh := (hη'.mul hψ').fderiv
  change fderiv ℝ dilationTest (t,x) = _ at hh
  constructor
  · rw [timeTest, hh]
    simp
    ring
  · rw [transportTest, hh]
    simp

private lemma minus_counterexample
    (positive : ∀ (b : ℝ → ℝ) (X : ℝ → ℝ → ℝ),
      Continuous b → IsFlow b X → weakSign 1 b X) :
    ∃ b : ℝ → ℝ, ∃ X : ℝ → ℝ → ℝ,
      LipschitzWith 1 b ∧ IsFlow b X ∧ ¬ weakSign (-1) b X := by
  refine ⟨id, dilation, LipschitzWith.id, dilation_flow, ?_⟩
  intro negative
  let m := ∫ x : ℝ, spaceBump x
  have hξ : ContDiff ℝ 1 spaceBump := spaceBump.contDiff
  have hiξ : Integrable (fun x : ℝ => spaceBump x) volume :=
    hξ.continuous.integrable_of_hasCompactSupport spaceBump.hasCompactSupport
  have hiξ' : Integrable (fun x : ℝ => x * deriv spaceBump x) :=
    (continuous_id.mul (hξ.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      (spaceBump.hasCompactSupport.deriv.mul_left)
  have hm : 0 < m := by
    refine (integral_pos_iff_support_of_nonneg (fun x => spaceBump.nonneg) hiξ).2
      (IsOpen.measure_pos volume hξ.continuous.isOpen_support ?_)
    exact ⟨0, (spaceBump.pos_of_mem_ball (Metric.mem_ball_self spaceBump.rOut_pos)).ne'⟩
  have hs : (∫ x : ℝ, x * deriv spaceBump x) = -m := by
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := (id : ℝ → ℝ)) (u' := fun _ => 1) (v := spaceBump)
      (v' := deriv spaceBump) (fun x _ => hasDerivAt_id x)
      (fun x _ => (hξ.differentiable_one x).hasDerivAt) hiξ'
      (by convert hiξ using 1; funext x; simp)
      ((continuous_id.mul hξ.continuous).integrable_of_hasCompactSupport
        spaceBump.hasCompactSupport.mul_left)
    simpa only [id_eq, one_mul] using h
  let A := fun t : ℝ => Real.exp (-t) * (deriv timeBump t * m)
  let B := fun t : ℝ => Real.exp (-t) * (timeBump t * (-m))
  have hη : ContDiff ℝ 1 timeBump := timeBump.contDiff
  have hcη : Continuous (fun t : ℝ => Real.exp (-t) * timeBump t) :=
    (Real.continuous_exp.comp continuous_neg).mul hη.continuous
  have hiη : Integrable (fun t : ℝ => Real.exp (-t) * timeBump t) volume :=
    hcη.integrable_of_hasCompactSupport timeBump.hasCompactSupport.mul_left
  have hA : Integrable A :=
    ((Real.continuous_exp.comp continuous_neg).mul
      ((hη.continuous_deriv le_rfl).mul continuous_const)).integrable_of_hasCompactSupport
      ((timeBump.hasCompactSupport.deriv.mul_right).mul_left)
  have hB : Integrable B :=
    ((Real.continuous_exp.comp continuous_neg).mul
      (hη.continuous.mul continuous_const)).integrable_of_hasCompactSupport
      ((timeBump.hasCompactSupport.mul_right).mul_left)
  have hBneg : (∫ t : ℝ, B t) < 0 := by
    have he : B = fun t : ℝ => (-m) * (Real.exp (-t) * timeBump t) := by
      funext t
      dsimp [B]
      ring
    rw [he, integral_const_mul]
    apply mul_neg_of_neg_of_pos (neg_lt_zero.mpr hm)
    have hnonneg : 0 ≤ (fun t : ℝ => Real.exp (-t) * timeBump t) :=
      fun t => mul_nonneg (Real.exp_pos _).le timeBump.nonneg
    refine (integral_pos_iff_support_of_nonneg hnonneg hiη).2
      (IsOpen.measure_pos volume hcη.isOpen_support ?_)
    exact ⟨2, mul_ne_zero (Real.exp_ne_zero _)
      (timeBump.pos_of_mem_ball (Metric.mem_ball_self timeBump.rOut_pos)).ne'⟩
  have eval (s t : ℝ) :
      (∫ x : ℝ, timeTest dilationTest t x + s * transportTest id dilationTest t x
          ∂Measure.map (dilation t) volume) = A t + s * B t := by
    simp_rw [(dilation_deriv _ _).1, (dilation_deriv _ _).2]
    rw [dilation_map, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      integral_add (hiξ.const_mul _) ((hiξ'.const_mul _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hs]
    simp only [smul_eq_mul, A, B, m] <;> ring
  have hp := positive id dilation continuous_id dilation_flow _ dilation_isTest
  have hn := negative _ dilation_isTest
  simp_rw [eval] at hp hn
  rw [integral_add hA (hB.const_mul _), integral_const_mul] at hp hn
  linarith

end Dilation

theorem solve :
    (∀ (n : ℕ) (b : Space n → Space n) (X : ℝ → Space n → Space n),
      (∃ K : NNReal, LipschitzWith K b) → IsFlow b X → weakSign 1 b X) ∧
    (∃ (b : ℝ → ℝ) (X : ℝ → ℝ → ℝ),
      LipschitzWith 1 b ∧ IsFlow b X ∧ ¬ weakSign (-1) b X) := by
  constructor
  · rintro n b X ⟨K, hb⟩ hX
    exact weak_plus b X hb.continuous hX
  · exact minus_counterexample weak_plus

end OMA.S_mo_432233

theorem OMA.solution : type_of% @OMA.S_mo_432233.main :=
  OMA.S_mo_432233.solve
