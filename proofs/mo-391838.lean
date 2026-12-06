import OMAStatements.S_mo_391838

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open OMA.S_mo_391838

namespace OMA.P_mo_391838

private lemma gaussLp (v : ℝ≥0) : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) :=
  memLp_id_gaussianReal' _ (by norm_num)

private lemma gaussSq (v : ℝ≥0) : (∫ x, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
  simpa [variance_id_gaussianReal] using (variance_eq_sub (gaussLp v)).symm

private lemma driftMeas : Measurable drift := by
  unfold drift
  fun_prop

private lemma driftNonneg (x : ℝ) : 0 ≤ drift x := by
  unfold drift
  positivity

private lemma driftLe (x : ℝ) : drift x ≤ 1 := by
  have h₁ : (1 : ℝ) ≤ Real.sqrt (1 + x ^ 2) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + x ^ 2 by nlinarith [sq_nonneg x])
  have h₂ : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (1 + x ^ 2)) := by
    simpa using Real.sqrt_le_sqrt h₁
  exact inv_le_one_of_one_le₀ h₂

/-- A quadratic minorant whose expectation uses only the second moment. -/
private lemma driftMinorant (n x : ℝ) (hn : 1 ≤ n) :
    (1 - x ^ 2 / (4 * n ^ 4)) / (2 * n) ≤ drift x := by
  have hpos : 0 < n := by linarith
  have hden : 0 < 4 * n ^ 4 := by positivity
  by_cases hx : x ^ 2 ≤ 4 * n ^ 4
  · have hpow : (1 : ℝ) ≤ n ^ 4 := one_le_pow₀ hn
    have hrad : 1 + x ^ 2 ≤ (2 * n) ^ 4 := by nlinarith
    have hroot : Real.sqrt (Real.sqrt (1 + x ^ 2)) ≤ 2 * n := by
      calc
        _ ≤ Real.sqrt (Real.sqrt ((2 * n) ^ 4)) :=
          Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hrad)
        _ = 2 * n := by
          rw [show (2 * n) ^ 4 = ((2 * n) ^ 2) ^ 2 by ring,
            Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * n)]
    have hrpos : 0 < Real.sqrt (Real.sqrt (1 + x ^ 2)) := by positivity
    calc
      _ ≤ 1 / (2 * n) :=
        div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
      _ ≤ drift x := by
        unfold drift
        rw [one_div]
        exact (inv_le_inv₀ (by positivity) hrpos).2 hroot
  · have hh : 1 ≤ x ^ 2 / (4 * n ^ 4) := by
      apply (le_div_iff₀ hden).2
      linarith
    exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (driftNonneg x)

private lemma meanDrift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W P)
    (n : ℝ) (hn : 1 ≤ n) (s : ℝ≥0) (hs : (s : ℝ) ≤ n ^ 4) :
    1 / (4 * n) ≤ ∫ ω, drift (W s ω) ∂P := by
  have hn' : 0 < n := by linarith
  have hL := hB.hasLaw_eval s
  have hX : AEMeasurable (W s) P := hL.aemeasurable
  have hsquare : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  have hiG : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 s) := (gaussLp s).integrable_sq
  have hI : Integrable (fun ω => W s ω ^ 2) P := by
    apply (integrable_map_measure hsquare.aestronglyMeasurable hX).1
    rwa [hL.map_eq]
  have hmoment : (∫ ω, W s ω ^ 2 ∂P) = (s : ℝ) := by
    rw [← integral_map hX hsquare.aestronglyMeasurable, hL.map_eq, gaussSq]
  have hbI : Integrable (fun ω => drift (W s ω)) P :=
    Integrable.of_bound (driftMeas.comp_aemeasurable hX).aestronglyMeasurable 1
      (ae_of_all P fun ω => by simpa [Real.norm_eq_abs, abs_of_nonneg (driftNonneg _)] using driftLe (W s ω))
  have hconst : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const _
  have h := integral_mono ((hconst.sub (hI.div_const _)).div_const _) hbI
    (fun ω => driftMinorant n (W s ω) hn)
  change (∫ ω, ((1 : ℝ) - W s ω ^ 2 / (4 * n ^ 4)) / (2 * n) ∂P) ≤ _ at h
  rw [integral_div, integral_sub hconst (hI.div_const _), integral_div, hmoment] at h
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul] at h
  refine le_trans ?_ h
  have hfour : 0 < 4 * n ^ 4 := by positivity
  have hfrac : (s : ℝ) / (4 * n ^ 4) ≤ 1 / 4 := by
    apply (div_le_iff₀ hfour).2
    linarith
  apply (le_div_iff₀ (show 0 < 2 * n by positivity)).2
  have heq : 1 / (4 * n) * (2 * n) = 1 / 2 := by
    field_simp
    norm_num
  rw [heq]
  linarith

private lemma gaussMarginal {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} {F : Ω → ℝ × ℝ} (hF : AEMeasurable F P) (hHF : Prod.fst ∘ F = H)
    {C : ℝ≥0} {v : ℝ≥0}
    (h : P.map F ≤ (C : ℝ≥0∞) • (gaussianReal 0 v).prod (gaussianReal 0 v)) :
    P.map H ≤ (C : ℝ≥0∞) • gaussianReal 0 v := by
  have hh := @Measure.map_mono (ℝ × ℝ) ℝ _ (inferInstance : MeasurableSpace ℝ)
    _ _ Prod.fst h measurable_fst
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hF, hHF,
    Measure.map_smul, Measure.map_fst_prod, measure_univ, one_smul] at hh
  exact hh

private theorem refute {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W₁ W₂ : ℝ≥0 → Ω → ℝ)
    (hB₁ : IsBrownianReal W₁ P) (hB₂ : IsBrownianReal W₂ P)
    (_ : Measurable (Function.uncurry W₁)) (hW₂ : Measurable (Function.uncurry W₂)) :
    ¬ ∃ C D : ℝ≥0, 0 < C ∧ 0 < D ∧ ∀ t : ℝ≥0, 0 < t →
      P.map (solutionAt W₁ W₂ t) ≤
        (C : ℝ≥0∞) • (gaussianReal 0 (D * t)).prod (gaussianReal 0 (D * t)) := by
  rintro ⟨C, D, _, _, h⟩
  let n : ℝ := 4 * (1 + (C : ℝ) * (D : ℝ)) + 1
  have hn : 1 ≤ n := by
    have hc : 0 ≤ (C : ℝ) * (D : ℝ) := by positivity
    dsimp [n]
    linarith
  have hn' : 0 < n := by linarith
  let t : ℝ≥0 := ⟨n ^ 4, by positivity⟩
  have htco : (t : ℝ) = n ^ 4 := rfl
  have ht : 0 < t := by change 0 < n ^ 4; positivity
  let m : Measure ℝ := volume.restrict (Icc 0 (t : ℝ))
  have : IsFiniteMeasure m := by dsimp [m]; infer_instance
  let F : ℝ × Ω → ℝ := fun p => drift (W₂ p.1.toNNReal p.2)
  have hF : Measurable F := by
    exact driftMeas.comp (hW₂.comp (by fun_prop : Measurable (fun p : ℝ × Ω => (p.1.toNNReal, p.2))))
  have hFi : Integrable F (m.prod P) :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      simpa [F, Real.norm_eq_abs, abs_of_nonneg (driftNonneg _)] using driftLe (W₂ p.1.toNNReal p.2))
  have hA : Integrable (fun ω => ∫ s, F (s, ω) ∂m) P := hFi.swap.integral_prod_left
  have hH : Integrable (horizontal W₁ W₂ t) P :=
    (hB₁.toIsPreBrownianReal.integrable_eval t).add hA
  have hVert : AEMeasurable (W₂ t) P := (hB₂.toIsPreBrownianReal.hasLaw_eval t).aemeasurable
  have hPair : AEMeasurable (solutionAt W₁ W₂ t) P := hH.aemeasurable.prodMk hVert
  have hlow : n ^ 4 / (4 * n) ≤ ∫ ω, horizontal W₁ W₂ t ω ∂P := by
    change _ ≤ ∫ ω, W₁ t ω + (∫ s, F (s, ω) ∂m) ∂P
    rw [integral_add (hB₁.toIsPreBrownianReal.integrable_eval t) hA,
      hB₁.toIsPreBrownianReal.integral_eval, zero_add, ← integral_prod_symm F hFi, integral_prod F hFi]
    have hh := integral_mono_ae (integrable_const (1 / (4 * n) : ℝ)) hFi.integral_prod_left ?_
    · have hvol : m.real univ = n ^ 4 := by
        simp [m, measureReal_restrict_apply, Real.volume_real_Icc, htco,
          max_eq_left (show 0 ≤ n ^ 4 by positivity)]
      simpa [integral_const, hvol, div_eq_mul_inv, smul_eq_mul] using hh
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with s hs
      apply meanDrift hB₂.toIsPreBrownianReal n hn s.toNNReal
      rw [Real.coe_toNNReal', max_eq_left hs.1, ← htco]
      exact hs.2
  have hm : P.map (horizontal W₁ W₂ t) ≤ (C : ℝ≥0∞) • gaussianReal 0 (D * t) :=
    gaussMarginal hPair (rfl : Prod.fst ∘ solutionAt W₁ W₂ t = horizontal W₁ W₂ t) (h t ht)
  have hGaussI : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (D * t)) :=
    (gaussLp (D * t)).integrable_sq
  have hMapI := hGaussI.of_measure_le_smul ENNReal.coe_ne_top hm
  have hSqI : Integrable (fun ω => (horizontal W₁ W₂ t ω) ^ 2) P :=
    (integrable_map_measure hMapI.aestronglyMeasurable hH.aemeasurable).1 hMapI
  have hu := integral_mono_measure hm (ae_of_all _ fun x : ℝ => sq_nonneg x)
    (hGaussI.smul_measure ENNReal.coe_ne_top)
  have hsquare : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  rw [integral_smul_measure, gaussSq, integral_map hH.aemeasurable hsquare.aestronglyMeasurable] at hu
  change (∫ ω, (horizontal W₁ W₂ t ω) ^ 2 ∂P) ≤ (C : ℝ) * ((D : ℝ) * n ^ 4) at hu
  have hpoint (x : ℝ) : x ≤ n ^ 2 + x ^ 2 / n ^ 2 := by
    have h' : (x - n ^ 2) * n ^ 2 ≤ x ^ 2 := by
      nlinarith [sq_nonneg (x - n ^ 2), sq_nonneg x, sq_nonneg (n ^ 2)]
    have hh := (le_div_iff₀ (show 0 < n ^ 2 by positivity)).2 h'
    linarith
  have hup := integral_mono hH ((integrable_const (n ^ 2)).add (hSqI.div_const _))
    (fun ω => hpoint (horizontal W₁ W₂ t ω))
  change _ ≤ ∫ ω, n ^ 2 + horizontal W₁ W₂ t ω ^ 2 / n ^ 2 ∂P at hup
  rw [integral_add (integrable_const _) (hSqI.div_const _), integral_const, integral_div] at hup
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hup
  have habs := hlow.trans (hup.trans
    (add_le_add (le_refl (n ^ 2)) (div_le_div_of_nonneg_right hu (sq_nonneg n))))
  have hpow : 0 < n ^ 2 := by positivity
  have hEq : (C : ℝ) * ((D : ℝ) * n ^ 4) / n ^ 2 = (C : ℝ) * (D : ℝ) * n ^ 2 := by
    field_simp <;> ring
  rw [hEq] at habs
  have hnEq : n ^ 4 / (4 * n) = n ^ 2 * (n / 4) := by field_simp <;> ring
  rw [hnEq] at habs
  have hFactored : n / 4 * n ^ 2 ≤ (1 + (C : ℝ) * (D : ℝ)) * n ^ 2 := by
    calc
      _ = n ^ 2 * (n / 4) := mul_comm _ _
      _ ≤ n ^ 2 + (C : ℝ) * (D : ℝ) * n ^ 2 := habs
      _ = _ := by rw [add_mul, one_mul]
  have hgap : 0 < n / 4 - (1 + (C : ℝ) * (D : ℝ)) := by
    dsimp [n]
    linarith
  have hstrict := mul_pos hgap hpow
  rw [sub_mul] at hstrict
  exact (not_lt_of_ge hFactored) (sub_pos.mp hstrict)

end OMA.P_mo_391838

theorem OMA.solution : type_of% @OMA.S_mo_391838.main := by
  intro Ω _ P _ W₁ W₂ h₁ h₂ hm₁ hm₂ _
  exact OMA.P_mo_391838.refute P W₁ W₂ h₁ h₂ hm₁ hm₂
