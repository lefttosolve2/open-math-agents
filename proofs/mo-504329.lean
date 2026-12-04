import OMAStatements.S_mo_504329

open OMA.S_mo_504329
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_504329.main := by
  intro A D _ _ _ _ Q R adj P hP _ _ S hS
  letI : R.IsRightAdjoint := ⟨Q, ⟨adj⟩⟩
  letI : Epi S.g := hS.epi_g
  letI : Mono S.f := hS.mono_f
  have lift (x : P ⟶ R.obj S.X₃) : ∃ y : P ⟶ R.obj S.X₂, y ≫ R.map S.g = x := by
    refine ⟨(adj.homEquiv P S.X₂) (Projective.factorThru ((adj.homEquiv P S.X₃).symm x) S.g), ?_⟩
    rw [← adj.homEquiv_naturality_right, Projective.factorThru_comp, Equiv.apply_symm_apply]
  have hg : Epi (R.map S.g) := by
    constructor
    intro Z a b hab
    apply hP
    intro X hX x
    have he : X = P := by
      first | exact hX | exact Eq.symm hX | cases hX <;> rfl
    subst X
    obtain ⟨y, rfl⟩ := lift x
    simpa only [Category.assoc] using congrArg (fun z => y ≫ z) hab
  haveI : Epi (S.map R).g := hg
  haveI : Mono (S.map R).f := by
    change Mono (R.map S.f)
    infer_instance
  have hK := hS.fIsKernel
  have hKR : IsLimit (KernelFork.ofι (S.map R).f (S.map R).zero) := by
    first
    | exact KernelFork.isLimitOfPreserves R hK
    | exact KernelFork.isLimitOfPreserves hK R
    | exact KernelFork.isLimitOfPreserves R _ hK
    | exact KernelFork.isLimitOfPreserves _ hK R
    | exact KernelFork.mapIsLimit R hK
    | exact KernelFork.mapIsLimit hK R
    | exact KernelFork.isLimitMapCone R hK
    | exact KernelFork.isLimitMapCone hK R
    | exact KernelFork.isLimitMapConeEquiv R hK
    | exact (KernelFork.isLimitMapConeEquiv R _).symm (isLimitOfPreserves R hK)
    | exact (KernelFork.isLimitMapConeEquiv R _).toFun (isLimitOfPreserves R hK)
    | exact (KernelFork.isLimitMapConeEquiv _ R).symm (isLimitOfPreserves R hK)
    | exact (KernelFork.isLimitMapConeEquiv _ R).toFun (isLimitOfPreserves R hK)
    | refine KernelFork.IsLimit.ofι _ _ ?_ ?_ ?_
      all_goals fail
  have ex : (S.map R).Exact := by
    first
    | exact ShortComplex.exact_of_f_is_kernel _ hKR
    | exact ShortComplex.exact_of_f_is_kernel hKR
    | exact ShortComplex.Exact.of_f_is_kernel _ hKR
    | exact ShortComplex.Exact.of_f_is_kernel hKR
    | exact?
  exact { exact := ex }
