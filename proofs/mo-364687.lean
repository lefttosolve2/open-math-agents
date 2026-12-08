import OMAStatements.S_mo_364687

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_364687

lemma singularReal : ∃ f : ℝ → ℂ, MemLp f 2 volume ∧ ¬ MemLp f ⊤ volume := by
  classical
  let S := Ioo (0 : ℝ) 1
  let g : ℝ → ℂ := fun x => (x ^ (-(1 : ℝ) / 4) : ℝ)
  have hS : MeasurableSet S := measurableSet_Ioo
  have hg : Measurable g := by dsimp [g]; fun_prop
  have heq (k : ℝ) : (fun x => ‖g x‖ ^ k) =ᵐ[volume.restrict S]
      (fun x => x ^ (-(1 : ℝ) / 4 * k)) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    have hx0 : 0 ≤ x := hx.1.le
    dsimp [g]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), Real.rpow_mul hx0]
  have hm (p : ENNReal) : MemLp (S.indicator g) p volume ↔ MemLp g p (volume.restrict S) :=
    memLp_indicator_iff_restrict (μ := volume) (f := g) hS
  refine ⟨S.indicator g, (hm 2).2 ?_, ?_⟩
  · apply (integrable_norm_rpow_iff hg.aestronglyMeasurable (by norm_num) (by simp)).mp
    rw [integrable_congr (heq (2 : ENNReal).toReal)]
    apply (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr
    norm_num
  · intro hbi
    have hb := (hm ⊤).1 hbi
    haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict S) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; dsimp [S]; rw [Real.volume_Ioo]; simp⟩
    have h4 : MemLp g 4 (volume.restrict S) := hb.mono_exponent (by simp)
    have hi := h4.integrable_norm_rpow (by norm_num) (by simp)
    have hn := (integrable_congr (heq (4 : ENNReal).toReal)).mp hi
    have hc := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hn
    norm_num at hc

lemma singular : ∃ f : ScalarFunction 1, MemLp f 2 volume ∧ ¬ MemLp f ⊤ volume := by
  obtain ⟨g, hg, hng⟩ := singularReal
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  refine ⟨g ∘ e, hg.comp_measurePreserving he, ?_⟩
  intro hf
  apply hng
  simpa [Function.comp_def, e] using hf.comp_measurePreserving he.symm

noncomputable def testOp (f : ScalarFunction 1) : ScalarFunction 1 := by
  classical
  exact fun _ => if MemLp f ⊤ volume then 0 else 1

lemma testOp_ae (f g : ScalarFunction 1) (h : f =ᵐ[volume] g) :
    testOp f =ᵐ[volume] testOp g := by
  apply Filter.Eventually.of_forall
  intro x
  have he := memLp_congr_ae (p := ⊤) h
  by_cases hf : MemLp f ⊤ volume
  · simp [testOp, hf, he.mp hf]
  · have hg : ¬ MemLp g ⊤ volume := fun hg => hf (he.mpr hg)
    simp [testOp, hf, hg]

lemma testOp_add (f g : ScalarFunction 1) (x : Fin 1 → ℝ) :
    ‖testOp (f + g) x‖ ≤ ‖testOp f x‖ + ‖testOp g x‖ := by
  by_cases hf : MemLp f ⊤ volume <;> by_cases hg : MemLp g ⊤ volume
  · simp [testOp, hf, hg, hf.add hg]
  all_goals
    by_cases hfg : MemLp (f + g) ⊤ volume <;> norm_num [testOp, hf, hg, hfg]

lemma testOp_left (F : ℕ → ScalarFunction 1) (h : MixedMemLp ⊤ ⊤ F) :
    MixedMemLp ⊤ 1 (fun j => testOp (F j)) := by
  have hc (j : ℕ) : MemLp (F j) ⊤ volume := by
    apply h.2.mono'_enorm (h.1 j)
    exact Filter.Eventually.of_forall fun x => by
      rw [eLpNorm_exponent_top, eLpNormEssSup_count]
      exact le_iSup (fun k => ‖F k x‖ₑ) j
  have he : (fun j => testOp (F j)) = (fun (_ : ℕ) (_ : Fin 1 → ℝ) => (0 : ℂ)) := by
    funext j x
    simp [testOp, hc j]
  rw [he]
  exact ⟨fun _ => aestronglyMeasurable_const, by simp⟩

lemma testOp_right (F : ℕ → ScalarFunction 1) :
    MixedMemLp ⊤ ⊤ (fun j => testOp (F j)) := by
  refine ⟨fun _ => aestronglyMeasurable_const, ?_⟩
  let c := eLpNorm (fun j => testOp (F j) 0) ⊤ Measure.count
  change MemLp (fun _ : Fin 1 → ℝ => c) ⊤ volume
  have hc : c ≤ 1 := by
    dsimp only [c]
    rw [eLpNorm_exponent_top, eLpNormEssSup_count]
    apply iSup_le
    intro j
    by_cases hj : MemLp (F j) ⊤ volume <;> simp [testOp, hj]
  exact memLp_top_const_enorm ((lt_of_le_of_lt hc (by simp)).ne)

lemma testOp_fail (f : ScalarFunction 1) (hf : ¬ MemLp f ⊤ volume) :
    ¬ MixedMemLp ⊤ 2 (fun _ => testOp f) := by
  intro h
  have hi : eLpNorm (fun _ : ℕ => (1 : ℂ)) 2 Measure.count = ⊤ := by
    rw [eLpNorm_const' _ (by norm_num) (by simp)]
    simp [ENNReal.top_rpow_of_pos]
  have hvol : (volume : Measure (Fin 1 → ℝ)) ≠ 0 := NeZero.ne _
  have hb := h.2.eLpNorm_lt_top
  simp [testOp, hf, hi, eLpNorm_exponent_top, eLpNormEssSup_const, hvol] at hb

end OMA.S_mo_364687

open OMA.S_mo_364687

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364687.main) := by
  intro h
  obtain ⟨f, hf, hnf⟩ := singular
  have hF : MixedMemLp 2 ⊤ (fun _ => f) := by
    refine ⟨fun _ => hf.1, ?_⟩
    simpa [eLpNorm_exponent_top, eLpNormEssSup_count] using hf.enorm
  have hc := h 1 ⊤ ⊤ 1 ⊤ ⊤ 1 ⊤ ⊤ 2 ⊤ ⊤ 2 (1 / 2)
    (by decide) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by norm_num) (by norm_num) (by simp)
    (by simp) (by simp) (by rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; simp)
    testOp (fun f g _ _ => testOp_ae f g) (fun f g _ _ => testOp_add f g)
    testOp_left (fun F _ => testOp_right F) (fun _ => f) hF
  exact testOp_fail f hnf hc
