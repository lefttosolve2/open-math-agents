import OMAStatements.S_mo_507480

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_507480.main := by
  intro C₁ C₂ A₁ A₂ _ _ _ _ _ _ _ _ i₁ i₂ _ _ _ _ _ _ F _ _ hKernel hCokernel S hS
  have kernelS : IsLimit (KernelFork.ofι S.f S.zero) :=
    isLimitOfReflects i₂ ((isLimitMapConeForkEquiv' i₂ S.zero).symm hS.fIsKernel)
  have cokernelS : IsColimit (CokernelCofork.ofπ S.g S.zero) :=
    isColimitOfReflects i₂ ((isColimitMapCoconeCoforkEquiv' i₂ S.zero).symm hS.gIsCokernel)
  let T := S.map F.inverse
  have kernelT : IsLimit (KernelFork.ofι T.f T.zero) :=
    isLimitForkMapOfIsLimit' F.inverse S.zero kernelS
  have cokernelT : IsColimit (CokernelCofork.ofπ T.g T.zero) :=
    isColimitCoforkMapOfIsColimit' F.inverse S.zero cokernelS
  let : PreservesLimit (parallelPair T.g 0) i₁ := hKernel T.g
  let : PreservesColimit (parallelPair T.f 0) i₁ := hCokernel T.f
  have kernelI : IsLimit (KernelFork.ofι (T.map i₁).f (T.map i₁).zero) :=
    isLimitForkMapOfIsLimit' i₁ T.zero kernelT
  have cokernelI : IsColimit (CokernelCofork.ofπ (T.map i₁).g (T.map i₁).zero) :=
    isColimitCoforkMapOfIsColimit' i₁ T.zero cokernelT
  exact ShortComplex.ShortExact.mk' ((T.map i₁).exact_of_f_is_kernel kernelI)
    (mono_of_isLimit_fork kernelI) (epi_of_isColimit_cofork cokernelI)
