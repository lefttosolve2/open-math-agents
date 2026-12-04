import OMAStatements.S_mo_359854

open MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_359854.main := by
  intro μ hμ F f g hF hg hpoint hnorm
  letI : IsFiniteMeasure μ := hμ
  have hf : TendstoInMeasure μ F atTop f := tendstoInMeasure_of_tendsto_ae hF hpoint
  have hgm : TendstoInMeasure μ F atTop g := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hF hg hnorm
  exact tendstoInMeasure_ae_unique hf hgm