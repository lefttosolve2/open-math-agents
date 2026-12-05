import OMAStatements.S_mo_507480

-- Problem: Implication of equivalence of categories on exact sequences, Tannakian formalism
-- Upstream: formal-conjectures statements/mo-507480.lean:0 (declaration OMA.S_mo_507480.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_507480.main := by
  intro C₁ C₂ A₁ A₂ _ _ _ _ _ _ _ _ i₁ i₂ _ _ _ _ _ _ F _ _ hL hC S hS
  have := hS.mono_f
  have := hS.epi_g
  have k2 : IsLimit (KernelFork.ofι (S.map i₂).f (S.map i₂).zero) := hS.exact.fIsKernel
  have c2 : IsColimit (CokernelCofork.ofπ (S.map i₂).g (S.map i₂).zero) := hS.exact.gIsCokernel
  have k2' : IsLimit (KernelFork.ofι S.f S.zero) :=
    isLimitOfReflects i₂ (((KernelFork.ofι S.f S.zero).isLimitMapConeEquiv i₂).symm k2)
  have c2' : IsColimit (CokernelCofork.ofπ S.g S.zero) :=
    isColimitOfReflects i₂ (((CokernelCofork.ofπ S.g S.zero).isColimitMapCoconeEquiv i₂).symm c2)
  have k1 : IsLimit ((KernelFork.ofι S.f S.zero).map F.inverse) :=
    KernelFork.mapIsLimit _ k2' F.inverse
  have c1 : IsColimit ((CokernelCofork.ofπ S.g S.zero).map F.inverse) :=
    CokernelCofork.mapIsColimit _ c2' F.inverse
  have := hL (F.inverse.map S.g)
  have := hC (F.inverse.map S.f)
  have k0 := KernelFork.mapIsLimit _ k1 i₁
  have c0 := CokernelCofork.mapIsColimit _ c1 i₁
  have k : IsLimit (KernelFork.ofι ((S.map F.inverse).map i₁).f ((S.map F.inverse).map i₁).zero) := k0
  have c : IsColimit (CokernelCofork.ofπ ((S.map F.inverse).map i₁).g ((S.map F.inverse).map i₁).zero) := c0
  have : Mono ((S.map F.inverse).map i₁).f := mono_of_isLimit_fork k
  have : Epi ((S.map F.inverse).map i₁).g := epi_of_isColimit_cofork c
  exact { exact := ((S.map F.inverse).map i₁).exact_of_f_is_kernel k }
