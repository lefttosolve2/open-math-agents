import OMAStatements.S_mo_68908

namespace FourierSupport

open MeasureTheory OMA.S_mo_68908
open scoped FourierTransform ComplexInnerProductSpace

noncomputable def center : Plane := EuclideanSpace.single 0 3

lemma norm_center : ‖center‖ = 3 := by simp [center]

abbrev testBall : Set Space := Metric.ball 0 1

noncomputable def testFunction : L2Space :=
  indicatorConstLp (s := testBall) 2 Metric.isOpen_ball.measurableSet measure_ball_lt_top.ne (1 : ℂ)

lemma testFunction_ne_zero : testFunction ≠ 0 := by
  have hnorm : 0 < ‖testFunction‖ := by
    unfold testFunction
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    have hmeasure : 0 < (volume : Measure Space).real (Metric.ball 0 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Space) zero_lt_one).ne'
        measure_ball_lt_top.ne
    exact mul_pos (by simp) (Real.rpow_pos_of_pos hmeasure _)
  exact norm_pos_iff.mp hnorm

lemma disjoint_snd {x : Space} (hx : x ∈ testBall) :
    x.snd ∉ Metric.ball center 1 := by
  intro h
  have hnorm : ‖x‖ < 1 := by simpa [testBall, Metric.mem_ball, dist_zero_right] using hx
  have hsnd := WithLp.norm_snd_le Plane x
  have hdist : ‖x.snd - center‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using h
  have htriangle := norm_sub_le x.snd (x.snd - center)
  rw [sub_sub_cancel, norm_center] at htriangle
  linarith

lemma orthogonal_product {f : L2Space} (hf : f ∈ products (Metric.ball center 1)) :
    ⟪testFunction, f⟫ = 0 := by
  obtain ⟨a, b, _, _, hb, hab⟩ := hf
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ _ : Space, (0 : ℂ) ∂volume := by
      apply integral_congr_ae
      filter_upwards [hab, show ∀ᵐ x ∂(volume : Measure Space), x ∉ testBall →
          testFunction x = 0 from indicatorConstLp_coeFn_notMem] with x hfx htx
      by_cases hx : x ∈ testBall
      · have hbzero : b x.snd = 0 := by
          by_contra hne
          exact disjoint_snd hx (hb (subset_tsupport b hne))
        simp [hfx, hbzero]
      · simp [htx hx]
    _ = _ := integral_zero _ _

end FourierSupport

open MeasureTheory OMA.S_mo_68908 FourierSupport
open scoped FourierTransform ComplexInnerProductSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68908.main) := by
  intro h
  have hd := h (Metric.ball center 1) Metric.isBounded_ball
  let F : L2Space →L[ℂ] ℂ := innerSL ℂ (𝓕 testFunction)
  have hsub : complexFourierSpan (Metric.ball center 1) ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    change ⟪𝓕 testFunction, 𝓕 f⟫ = 0
    rw [Lp.inner_fourier_eq]
    exact orthogonal_product hf
  have hc : IsClosed (F.ker : Set L2Space) := F.isClosed_ker
  have hmem := closure_minimal (show (complexFourierSpan (Metric.ball center 1) : Set L2Space) ⊆
      (F.ker : Set L2Space) from hsub) hc (hd (𝓕 testFunction))
  have hz : ⟪𝓕 testFunction, 𝓕 testFunction⟫ = 0 := hmem
  rw [Lp.inner_fourier_eq, inner_self_eq_zero] at hz
  exact testFunction_ne_zero hz
