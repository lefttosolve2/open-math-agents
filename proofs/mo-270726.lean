import OMAStatements.S_mo_270726

open OMA.S_mo_270726 MeasureTheory Filter
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_270726.main := by
  classical
  intro p hp _ f hfinite hf
  have congrRep {u v : ℝ → EReal} (h : u =ᵐ[volume] v) :
      representative u = representative v := by
    funext x
    simp only [representative, show ballMean u = ballMean v from
      funext₂ fun _ _ => average_congr (ae_restrict_of_ae (h.fun_comp EReal.toReal))]
  have ha : representative f =ᵐ[volume] f := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume (hf.locallyIntegrable hp) 0,
      hfinite] with x hx hfin
    have h : Tendsto (ballMean f x) (𝓝[>] 0) (𝓝 (f x).toReal) :=
      hx (fun _ => x) id tendsto_id (by simp)
    rw [representative, if_pos ⟨_, h⟩, h.limUnder_eq, EReal.coe_toReal hfin.1 hfin.2]
  refine ⟨_, ⟨ha, congrFun (congrRep ha).symm⟩, fun g ⟨hg, hfixed⟩ => (funext hfixed).trans (congrRep hg)⟩
