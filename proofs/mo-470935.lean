import OMAStatements.S_mo_470935

open OMA.S_mo_470935

namespace OMA.P_mo_470935
end OMA.P_mo_470935

open CategoryTheory TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_470935.main := by
  intro k _ V _ _ W _ _ F
  constructor
  · intro h
    obtain ⟨hadd, halg, hfst⟩ := h
    generalize hg : (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm F = g
      at hadd halg hfst
    have hinr : ∀ v, g (inr v) = inr (g (inr v)).snd := by
      intro v
      ext
      · simp [hfst]
      · simp
    have hinl : ∀ r : k, g (inl r) = inl r := by
      intro r
      have := halg r
      simpa [TrivSqZeroExt.algebraMap_eq_inl] using this
    let f : V →ₗ[k] W :=
      { toFun := fun v => (g (inr v)).snd
        map_add' := fun a b => by rw [inr_add, hadd, snd_add]
        map_smul' := fun r a => by
          have h1 : (inr (r • a) : TrivSqZeroExt k V) = inl r * inr a := by
            ext <;> simp
          rw [h1, map_mul, hinl, hinr a]
          simp }
    have hfg : (TrivSqZeroExt.map f).toMonoidHom = g := by
      ext x
      · simp [hfst]
      · have hx : x = inl x.fst + inr x.snd := (inl_fst_add_inr_snd_eq x).symm
        conv_rhs => rw [hx, hadd, hinl, hinr]
        simp [f]
    refine ⟨f, ?_, ?_⟩
    · show SingleObj.mapHom _ _ _ = F
      rw [hfg, ← hg]
      exact Equiv.apply_symm_apply _ _
    · intro f' hf'
      have h2 : (TrivSqZeroExt.map f').toMonoidHom = g := by
        rw [← hg, ← hf']
        exact (Equiv.symm_apply_apply _ _).symm
      ext a
      have := congrArg (fun h => (h (inr a)).snd) h2
      simpa [f] using this
  · rintro ⟨f, rfl, -⟩
    have hg : (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm (encodedFunctor f)
        = (TrivSqZeroExt.map f).toMonoidHom := Equiv.symm_apply_apply _ _
    refine ⟨?_, ?_, ?_⟩
    · intro x y; rw [hg]; simp
    · intro r; rw [hg]; simp
    · intro x; rw [hg]; simp
