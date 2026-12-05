import OMAStatements.S_arxiv_1907_04714

open OMA.S_arxiv_1907_04714

namespace OMA.P_arxiv_1907_04714
theorem iso {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (a : E →L[ℂ] F) (b : F →L[ℂ] E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hab : a.comp b = ContinuousLinearMap.id ℂ F) (y : F) : ‖b y‖ = ‖y‖ := by
  apply le_antisymm
  · calc ‖b y‖ ≤ ‖b‖ * ‖y‖ := b.le_opNorm y
      _ ≤ 1 * ‖y‖ := by gcongr
      _ = ‖y‖ := one_mul _
  · have h : a (b y) = y := by simpa using congrArg (fun f => f y) hab
    calc ‖y‖ = ‖a (b y)‖ := by rw [h]
      _ ≤ ‖a‖ * ‖b y‖ := a.le_opNorm _
      _ ≤ 1 * ‖b y‖ := by gcongr
      _ = ‖b y‖ := one_mul _
end OMA.P_arxiv_1907_04714

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04714.main := by
  intro E F _ _ _ _ _ _ a b ha hb hab
  have hb' := OMA.P_arxiv_1907_04714.iso a b ha hb hab
  have ha' := OMA.P_arxiv_1907_04714.iso (ContinuousLinearMap.adjoint b) (ContinuousLinearMap.adjoint a)
    (by rwa [LinearIsometryEquiv.norm_map]) (by rwa [LinearIsometryEquiv.norm_map])
    (by rw [← ContinuousLinearMap.adjoint_comp, hab]; exact ContinuousLinearMap.adjoint_id)
  have key : ContinuousLinearMap.adjoint a = b := by
    ext y
    have h : a (b y) = y := by simpa using congrArg (fun f => f y) hab
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, @norm_sub_sq ℂ, ha' y, hb' y,
      ContinuousLinearMap.adjoint_inner_left, h, inner_self_eq_norm_sq]
    ring
  refine ⟨?_, ?_⟩
  · rw [← ContinuousLinearMap.one_def]
    exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self b).mp hb'
  · rw [← key, ContinuousLinearMap.adjoint_adjoint]
