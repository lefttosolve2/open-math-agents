import OMAStatements.S_mo_410460

open OMA.S_mo_410460

private theorem mo410460_chart
    {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : E → Y} {D : E →L[ℝ] Y} {e : E → E} {P : E → Y →L[ℝ] Y}
    (hF0 : F 0 = 0) (hF : HasFDerivAt F D 0)
    (he0 : e 0 = 0) (he : HasFDerivAt e (ContinuousLinearMap.id ℝ E) 0)
    (hP0 : P 0 = ContinuousLinearMap.id ℝ Y) (hP : DifferentiableAt ℝ P 0) :
    HasFDerivAt (fun x => P x (F (e x))) D 0 := by
  have hFe : HasFDerivAt F D (e 0) := by
    simpa only [he0] using hF
  have hG : HasFDerivAt (fun x => F (e x)) D 0 := by
    simpa [Function.comp_def] using hFe.comp 0 he
  convert hP.hasFDerivAt.clm_apply hG using 1
  ext x
  simp [he0, hF0, hP0]

theorem OMA.solution : type_of% @OMA.S_mo_410460.main := by
  intro E Y _ _ _ _ F D e₁ e₂ P₁ P₂ hF0 hF he₁0 he₂0 he₁ he₂ hP₁0 hP₂0 hP₁ hP₂
  exact ⟨mo410460_chart hF0 hF he₁0 he₁ hP₁0 hP₁,
    mo410460_chart hF0 hF he₂0 he₂ hP₂0 hP₂⟩
