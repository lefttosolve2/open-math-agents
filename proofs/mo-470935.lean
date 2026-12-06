import OMAStatements.S_mo_470935

open CategoryTheory TrivSqZeroExt OMA.S_mo_470935

open scoped OMA.S_mo_470935

theorem OMA.solution : type_of% @OMA.S_mo_470935.main := by
  intro k _ V _ _ W _ _ F
  let e := SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)
  have inj : Function.Injective (encodedFunctor (k := k) (V := V) (W := W)) := by
    intro f g h
    have h' := e.injective h
    ext x
    have hx := congrArg (fun m : TrivSqZeroExt k V →* TrivSqZeroExt k W => (m (inr x)).snd) h'
    simpa using hx
  constructor
  · rintro ⟨ha, hk, hp⟩
    let g := e.symm F
    let a : TrivSqZeroExt k V →ₐ[k] TrivSqZeroExt k W :=
      { g with
        map_zero' := by
          change g 0 = 0
          simpa only [map_zero] using hk 0
        map_add' := ha
        commutes' := hk }
    let f := sndHom k W ∘ₗ a.toLinearMap ∘ₗ inrHom k V
    have he : TrivSqZeroExt.map f = a := by
      apply algHom_ext
      intro x
      apply TrivSqZeroExt.ext
      · change (TrivSqZeroExt.map f (inr x)).fst = (g (inr x)).fst
        simpa using (hp (inr x)).symm
      · simp [f]
    refine ⟨f, ?_, fun f' hf' => inj (hf'.trans ?_)⟩
    · change e (TrivSqZeroExt.map f).toMonoidHom = F
      rw [he]
      exact e.apply_symm_apply F
    · change F = e (TrivSqZeroExt.map f).toMonoidHom
      rw [he]
      exact (e.apply_symm_apply F).symm
  · rintro ⟨f, rfl, _⟩
    unfold preservesStructure
    have he : e.symm (encodedFunctor f) = (TrivSqZeroExt.map f).toMonoidHom :=
      e.symm_apply_apply _
    change (∀ x y, e.symm (encodedFunctor f) (x + y) =
      e.symm (encodedFunctor f) x + e.symm (encodedFunctor f) y) ∧ _
    rw [he]
    exact ⟨(TrivSqZeroExt.map f).map_add, (TrivSqZeroExt.map f).commutes, fst_map f⟩
