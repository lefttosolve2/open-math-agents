import OMAStatements.S_mo_302981

open OMA.S_mo_302981

theorem OMA.solution : type_of% @OMA.S_mo_302981.main := by
  intro 𝕜 _ H K _ _ _ _ _ _ T
  let ι : T.ker →L[𝕜] H := T.ker.subtypeL
  refine ⟨T.ker, inferInstance, inferInstance,
    (ContinuousLinearMap.isClosed_ker T).completeSpace_coe, ι, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    exact x.property
  · apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right 𝕜
    intro y
    change inner 𝕜 ((ContinuousLinearMap.adjoint ι) (ι x)) y = inner 𝕜 x y
    calc
      inner 𝕜 ((ContinuousLinearMap.adjoint ι) (ι x)) y =
          inner 𝕜 (ι x) (ι y) :=
        ContinuousLinearMap.adjoint_inner_left ι y (ι x)
      _ = inner 𝕜 x y := rfl
  · intro X _ _ _ f hf
    have hf' : ∀ x, f x ∈ T.ker := by
      intro x
      change T (f x) = 0
      exact congrArg (fun S : X →L[𝕜] K => S x) hf
    let g : X →L[𝕜] T.ker := f.codRestrict T.ker hf'
    refine ⟨g, ?_, ?_⟩
    · apply ContinuousLinearMap.ext
      intro x
      rfl
    · intro y hy
      apply ContinuousLinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun S : X →L[𝕜] H => S x) hy
