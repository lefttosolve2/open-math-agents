import OMAStatements.S_mo_203006

open MeasureTheory OMA.S_mo_203006
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_203006.main := by
  constructor
  · intro n m _ μ _ f g hf hg
    have hfg : Measurable (fun x => (f x, g x)) :=
      hf.continuous.measurable.prodMk hg.continuous.measurable
    refine ⟨Measure.map_map measurable_fst hfg, Measure.map_map measurable_snd hfg, ?_⟩
    exact Measure.map_map (measurable_fst.add measurable_snd) hfg
  · let p : Coordinates 2 := fun _ => 1
    let q : Coordinates 2 := fun _ => -1
    let f : Coordinates 2 → ℝ := fun x => x 0
    let μ : Measure (Coordinates 2) := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac p + Measure.dirac q)
    let L : Coordinates 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
    have hf : ContDiff ℝ ⊤ f := L.contDiff
    have hhalf : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]
    have hμ : IsProbabilityMeasure μ := ⟨by
      norm_num [μ, Measure.smul_apply, Measure.add_apply, hhalf]⟩
    have law (k : Coordinates 2 → ℝ) (hk : Measurable k) :
        μ.map k = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (k p) + Measure.dirac (k q)) := by
      simp [μ, Measure.map_add, hk]
    refine ⟨μ, f, f, -f, hμ, hf, hf, hf.neg, ?_, ?_⟩
    · rw [law f hf.continuous.measurable, law (-f) hf.neg.continuous.measurable]
      simp [f, p, q, add_comm]
    · change μ.map (fun x => f x + f x) ≠ μ.map (fun x => f x + -f x)
      rw [law _ (hf.add hf).continuous.measurable, law _ (hf.add hf.neg).continuous.measurable]
      intro h
      have he := congrArg (fun ν : Measure ℝ => ν {0}) h
      norm_num [Measure.smul_apply, Measure.add_apply, f, p, q, Measure.dirac_apply,
        MeasurableSet.singleton, hhalf] at he
