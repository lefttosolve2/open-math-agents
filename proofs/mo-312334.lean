import OMAStatements.S_mo_312334

-- The bound and the obstruction from equal marginals are discussed at
-- https://mathoverflow.net/a/312338.

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace OMA.P_mo_312334

open OMA.S_mo_312334

private theorem jointBound (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (J : Measure (X × X)) (hJ : IsCoupling P Q J)
    (K : ℝ≥0) (f : X × X → ℝ) (hf : LipschitzWith K f)
    (hprod : Integrable f (P.prod Q)) (hjoint : Integrable f J) :
    ENNReal.ofReal (meanGap P Q J f) ≤ K * W₁ (P.prod Q) J := by
  let _ : IsProbabilityMeasure J := ⟨by
    have h : J.map (Prod.fst : X × X → X) univ = 1 := by
      rw [hJ.1, measure_univ]
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] using h⟩
  let _ : Nonempty {γ : Measure ((X × X) × (X × X)) // IsCoupling (P.prod Q) J γ} :=
    ⟨⟨(P.prod Q).prod J, by simp [IsCoupling]⟩⟩
  rw [W₁, ENNReal.mul_iInf (by simp)]
  refine le_iInf fun γ => ?_
  have hfst : Integrable f (γ.val.map Prod.fst) := γ.property.1.symm ▸ hprod
  have hsnd : Integrable f (γ.val.map Prod.snd) := γ.property.2.symm ▸ hjoint
  have efst := integral_map measurable_fst.aemeasurable hfst.aestronglyMeasurable
  have esnd := integral_map measurable_snd.aemeasurable hsnd.aestronglyMeasurable
  rw [γ.property.1] at efst
  rw [γ.property.2] at esnd
  rw [meanGap, ← Real.dist_eq, ← edist_dist, efst, esnd]
  calc
    _ ≤ ∫⁻ z, edist (f z.1) (f z.2) ∂γ.val :=
      edist_integral_le_lintegral_edist (hfst.comp_measurable measurable_fst)
        (hsnd.comp_measurable measurable_snd)
    _ ≤ ∫⁻ z, (K : ℝ≥0∞) * edist z.1 z.2 ∂γ.val := lintegral_mono fun z => hf z.1 z.2
    _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top

private noncomputable def twoPoint {X : Type} [MeasurableSpace X] (a b : X) : Measure X :=
  ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b)

private theorem integrable_twoPoint {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (f : X → ℝ) (a b : X) : Integrable f (twoPoint a b) := by
  exact ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
    (by simp)

private theorem integral_twoPoint {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (f : X → ℝ) (a b : X) : (∫ x, f x ∂twoPoint a b) = (f a + f b) / 2 := by
  rw [twoPoint, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp [div_eq_mul_inv, mul_comm]

private theorem twoPointExample (t : ℝ) (ht : 0 < t) :
    ∃ (P : Measure ℝ) (J : Measure (ℝ × ℝ)), IsProbabilityMeasure P ∧ IsCoupling P P J ∧
      J ≠ P.prod P ∧ Integrable (fun z => dist z.1 z.2) (P.prod P) ∧
      Integrable (fun z => dist z.1 z.2) J ∧ W₁ P P = 0 ∧
      meanGap P P J (fun z => dist z.1 z.2) = t / 2 := by
  let P := twoPoint (0 : ℝ) t
  let J := twoPoint ((0 : ℝ), (0 : ℝ)) (t, t)
  have prob : IsProbabilityMeasure P := ⟨by
    simp only [P, twoPoint, Measure.smul_apply, Measure.add_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, ENNReal.coe_inv_two]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, mul_comm]
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp)⟩
  let _ := prob
  have coupling : IsCoupling P P J := by
    constructor <;> simp [P, J, twoPoint, Measure.map_add, Measure.map_smul,
      Measure.map_dirac', measurable_fst, measurable_snd]
  have hprod : Integrable (fun z : ℝ × ℝ => dist z.1 z.2) (P.prod P) := by
    refine (integrable_prod_iff ((continuous_fst.dist continuous_snd).aestronglyMeasurable)).2 ?_
    exact ⟨Eventually.of_forall fun x => integrable_twoPoint (dist x) 0 t,
      integrable_twoPoint _ 0 t⟩
  have hjoint : Integrable (fun z : ℝ × ℝ => dist z.1 z.2) J := integrable_twoPoint _ _ _
  have ep : (∫ z : ℝ × ℝ, dist z.1 z.2 ∂(P.prod P)) = t / 2 := by
    rw [integral_prod _ hprod]
    simp [P, integral_twoPoint, Real.dist_eq, abs_sub_comm, abs_of_nonneg ht.le]
  have ej : (∫ z : ℝ × ℝ, dist z.1 z.2 ∂J) = 0 := by
    simp [J, integral_twoPoint]
  have different : J ≠ P.prod P := by
    intro h
    rw [h, ep] at ej
    linarith
  have zeroCost : W₁ P P = 0 := by
    apply le_antisymm _ bot_le
    refine (iInf_le _ (⟨J, coupling⟩ : {γ // IsCoupling P P γ})).trans ?_
    simp [J, twoPoint, lintegral_smul_measure, lintegral_add_measure]
  exact ⟨P, J, prob, coupling, different, hprod, hjoint, zeroCost,
    by simp [meanGap, ep, ej, abs_of_nonneg (by positivity : 0 ≤ t / 2)]⟩

end OMA.P_mo_312334

open OMA.S_mo_312334 OMA.P_mo_312334 in
theorem OMA.solution : type_of% @OMA.S_mo_312334.main := by
  constructor
  · intro X _ _ _ P Q _ _ J hc _ K f hf hp hj
    exact jointBound X P Q J hc K f hf hp hj
  · intro h
    obtain ⟨B, hB⟩ := h ℝ (fun z => dist z.1 z.2) LipschitzWith.dist
    let t := 2 * (|B 0| + 1)
    have ht : 0 < t := by dsimp [t]; positivity
    obtain ⟨P, J, prob, hc, hne, hp, hj, hw, hg⟩ := twoPointExample t ht
    let _ := prob
    have hb := hB P P J hc hne hp hj
    rw [hw, hg] at hb
    dsimp [t] at hb
    linarith [le_abs_self (B 0)]
