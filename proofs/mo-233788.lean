import OMAStatements.S_mo_233788

theorem OMA.solution : type_of% @OMA.S_mo_233788.main := by
  intro X K _ _ _ _ ι hι f
  have hclosed : IsClosed (Set.range ι)ᶜ := hι.isOpen_range.isClosed_compl
  let fre : C(↥((Set.range ι)ᶜ), ℝ) := ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
  let fim : C(↥((Set.range ι)ᶜ), ℝ) := ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩
  obtain ⟨Fre, hre⟩ := ContinuousMap.exists_restrict_eq hclosed fre
  obtain ⟨Fim, him⟩ := ContinuousMap.exists_restrict_eq hclosed fim
  refine ⟨⟨fun x => (Fre x : ℂ) + (Fim x : ℂ) * Complex.I,
    (Complex.continuous_ofReal.comp Fre.continuous).add
      ((Complex.continuous_ofReal.comp Fim.continuous).mul continuous_const)⟩, fun ξ => ?_⟩
  have h1 : Fre ξ = (f ξ).re := congrFun (congrArg DFunLike.coe hre) ξ
  have h2 : Fim ξ = (f ξ).im := congrFun (congrArg DFunLike.coe him) ξ
  change (Fre ξ : ℂ) + (Fim ξ : ℂ) * Complex.I = f ξ
  rw [h1, h2, Complex.re_add_im]
