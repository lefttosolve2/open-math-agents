import OMAStatements.S_mo_264683

open MeasureTheory OMA.S_mo_264683
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_264683.main := by
  intro G _ _ _ _ _ _ _ μ _ _ T f
  let L (g : G) : C(G, G) :=
    ⟨fun t => g⁻¹ * t, continuous_const.mul continuous_id⟩
  have hL : Continuous L :=
    ContinuousMap.continuous_of_continuous_uncurry L (by
      change Continuous (fun p : G × G => p.1⁻¹ * p.2)
      fun_prop)
  have hp (g : G) : MeasurePreserving (L g) μ μ :=
    ⟨(L g).continuous.measurable, map_mul_left_eq_self μ g⁻¹⟩
  have strong {v : G → Lp ℂ 2 μ} (hv : Continuous v) :
      Continuous (fun g => leftTranslation μ g (v g)) :=
    hv.compMeasurePreservingLp hL hp (by norm_num)
  have hinv : Continuous (fun g : G => leftTranslation μ g⁻¹ f) :=
    (strong (v := fun _ => f) continuous_const).comp continuous_inv
  exact strong (T.continuous.comp hinv)
