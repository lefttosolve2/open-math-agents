import OMAStatements.S_arxiv_2607_06688

namespace OMA.P_arxiv_2607_06688

open OMA.S_arxiv_2607_06688

theorem solution : type_of% @OMA.S_arxiv_2607_06688.main := by
  intro E K _ _ _ _ _ _ U _ J hJ ω hω _ μ p t hp df v hd hdual hflow
  have hcomp : HasDerivAt (fun s => ‖μ (p s)‖ ^ 2 / 2) (df (-(J v))) t :=
    hd.comp_hasDerivAt t hflow
  refine hcomp.congr_deriv ?_
  have hskew : ω (p t) (J v) v = -ω (p t) v (J v) := by
    have hsum := hω (p t) hp (v + J v)
    simp only [map_add, add_apply, hω (p t) hp v, hω (p t) hp (J v),
      zero_add, add_zero] at hsum
    linarith
  unfold metricSq
  rw [← hdual, hJ v, map_neg, map_neg, hskew]
  ring

end OMA.P_arxiv_2607_06688

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06688.main :=
  OMA.P_arxiv_2607_06688.solution
