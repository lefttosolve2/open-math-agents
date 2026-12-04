import OMAStatements.S_mo_238120

open Filter MeasureTheory Set
open scoped ENNReal

private lemma tailIntegrable {Ω : Type} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (g : Ω → ℝ) :
    IntegrableOn (fun t : ℝ => ν.real {x | t ≤ g x}) (Ioc 0 1) volume := by
  have hanti : Antitone (fun t : ℝ => ν.real {x | t ≤ g x}) := by
    intro x y hxy
    exact measureReal_mono (fun _ hz => hxy.trans hz)
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
  apply Integrable.of_bound hanti.measurable.aestronglyMeasurable (ν.real univ)
  apply ae_of_all
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

theorem OMA.solution : type_of% @OMA.S_mo_238120.main := by
  intro Ω m μ _ a ha X α hX hbound hmix
  letI : MeasurableSpace Ω := m
  dsimp only
  let g : Ω → ℝ := fun x => (X x + 1) / 2
  let d : Ω → ℝ := fun x => μ[X | a] x - ∫ u, X u ∂μ
  let A : Set Ω := {x | 0 ≤ d x}
  have hXi : Integrable X μ := by
    apply Integrable.of_bound hX.aestronglyMeasurable 1
    simpa only [Real.norm_eq_abs] using hbound
  have hgm : Measurable g := by dsimp [g]; fun_prop
  have hg0 : 0 ≤ᵐ[μ] g := by
    filter_upwards [hbound] with x hx
    change 0 ≤ (X x + 1) / 2
    linarith [(abs_le.mp hx).1]
  have hg1 : g ≤ᵐ[μ] (fun _ => 1) := by
    filter_upwards [hbound] with x hx
    dsimp [g]
    linarith [(abs_le.mp hx).2]
  have hgi : Integrable g μ := by
    apply Integrable.of_bound hgm.aestronglyMeasurable 1
    filter_upwards [hg0, hg1] with x h₀ h₁
    simpa only [Real.norm_eq_abs, abs_of_nonneg h₀] using h₁
  have hdm : StronglyMeasurable[a] d :=
    stronglyMeasurable_condExp.sub stronglyMeasurable_const
  have hdi : Integrable d μ := integrable_condExp.sub (integrable_const _)
  have hAm : MeasurableSet[a] A :=
    StronglyMeasurable.measurableSet_le stronglyMeasurable_const hdm
  have hA : @MeasurableSet Ω m A := ha A hAm
  have hmean : |∫ x, X x ∂μ| ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
      (f := X) (by simpa only [Real.norm_eq_abs] using hbound)
    simpa [Real.norm_eq_abs] using h
  have hd2 : ∀ᵐ x ∂μ, |d x| ≤ 2 := by
    filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := a) hbound] with x hx
    calc
      |d x| ≤ |μ[X | a] x| + |∫ u, X u ∂μ| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hld : (∫ x, d x ∂μ) = 0 := by
    unfold d
    rw [integral_sub integrable_condExp (integrable_const _), integral_condExp ha]
    simp
  have habs : (∫ x, |d x| ∂μ) = 2 * ∫ x in A, d x ∂μ := by
    have hcomp := integral_add_compl hA hdi
    have ham := integral_norm_eq_pos_sub_neg hdi
    rw [← setIntegral_neg_eq_setIntegral_nonpos hdi.aestronglyMeasurable] at ham
    simp only [Real.norm_eq_abs] at ham
    have hAc : Aᶜ = {x | d x < 0} := by ext x; simp [A, not_le]
    rw [hAc, hld] at hcomp
    change (∫ x, |d x| ∂μ) = _ at ham
    rw [ham]
    change (∫ x in A, d x ∂μ) - (∫ x in {x | d x < 0}, d x ∂μ) = _
    linarith
  have hxg (ν : Measure Ω) [IsFiniteMeasure ν] (h : Integrable g ν) :
      (∫ x, X x ∂ν) = 2 * (∫ x, g x ∂ν) - ν.real univ := by
    have hxg' : X = fun x => 2 * g x - 1 := by funext x; dsimp [g]; ring
    conv_lhs => rw [hxg']
    rw [integral_sub (h.const_mul _) (integrable_const _), integral_const_mul, integral_const]
    simp [measureReal_def]
  have htail :
      (∫ x in A, g x ∂μ) ≤ μ.real A * (∫ x, g x ∂μ) + α := by
    let ν := μ.restrict A
    let I := Ioc (0 : ℝ) 1
    have hi (v : Measure Ω) [IsFiniteMeasure v] :
        IntegrableOn (fun t => v.real {x | t ≤ g x}) I volume :=
      tailIntegrable v g
    rw [hgi.restrict.integral_eq_integral_Ioc_meas_le (ae_restrict_of_ae hg0) (ae_restrict_of_ae hg1),
      hgi.integral_eq_integral_Ioc_meas_le hg0 hg1]
    have hconst : IntegrableOn (fun _ : ℝ => α) I volume := by
      exact integrableOn_const (hs := by simp [I, Real.volume_Ioc]) (hC := by simp)
    calc
      _ ≤ ∫ t in I, μ.real A * μ.real {x | t ≤ g x} + α := by
        apply integral_mono_ae (hi ν) (((hi μ).const_mul _).add hconst)
        apply ae_of_all
        intro t
        let B : Set Ω := {x | t ≤ g x}
        have hB : MeasurableSet B := measurableSet_le measurable_const hgm
        have hXB : MeasurableSet[MeasurableSpace.comap X inferInstance] B := by
          refine ⟨Ici (2 * t - 1), measurableSet_Ici, ?_⟩
          ext x
          change 2 * t - 1 ≤ X x ↔ t ≤ g x
          dsimp [g]
          constructor <;> intro h <;> linarith
        have hdis := le_abs_self (μ.real (A ∩ B) - μ.real A * μ.real B)
        have hm := hmix A B hAm hXB
        change ν.real B ≤ μ.real A * μ.real B + α
        rw [measureReal_restrict_apply hB, Set.inter_comm]
        linarith
      _ = _ := by
        rw [integral_add ((hi μ).const_mul _) hconst, integral_const_mul, setIntegral_const]
        simp [I, measureReal_def, Real.volume_Ioc]
  have hset : (∫ x in A, d x ∂μ) =
      2 * ((∫ x in A, g x ∂μ) - μ.real A * (∫ x, g x ∂μ)) := by
    unfold d
    rw [integral_sub integrable_condExp.restrict (integrable_const _), setIntegral_condExp ha hXi hAm,
      setIntegral_const, hxg (μ.restrict A) hgi.restrict, hxg μ hgi,
      measureReal_restrict_apply_univ]
    simp [smul_eq_mul]
    ring
  have hL1 : (∫ x, |d x| ∂μ) ≤ 4 * α := by rw [habs, hset]; linarith
  refine ⟨hL1, ?_⟩
  calc
    _ ≤ ∫ x, |d x| / 4 ∂μ := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun x => sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _))
      · exact hdi.abs.div_const _
      · filter_upwards [hd2] with x hx
        let r := |d x|
        have hr : 0 ≤ r := abs_nonneg _
        change r ≤ 2 at hx
        have hs : |(r / 4) ^ 2| ≤ 1 := by
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith [mul_nonneg hr (sub_nonneg.mpr hx)]
        have he := (le_abs_self (Real.exp ((r / 4) ^ 2) - 1)).trans
          (Real.abs_exp_sub_one_le hs)
        rw [abs_of_nonneg (sq_nonneg _)] at he
        change Real.exp ((r / 4) ^ 2) - 1 ≤ r / 4
        nlinarith [mul_nonneg hr (sub_nonneg.mpr hx)]
    _ = (∫ x, |d x| ∂μ) / 4 := integral_div _ _
    _ ≤ α := by linarith
