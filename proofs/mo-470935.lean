import OMAStatements.S_mo_470935

open CategoryTheory TrivSqZeroExt
open scoped OMA.S_mo_470935
open OMA.S_mo_470935

theorem OMA.solution : type_of% @OMA.S_mo_470935.main := by
  intro k _ V _ _ W _ _ F
  let e := SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)
  let g := e.symm F
  constructor
  · rintro ⟨hadd,hscalar,hfst⟩
    have hsc (r : k) : g (inl r) = inl r := hscalar r
    let f : V →ₗ[k] W :=
      { toFun := fun x => (g (inr x)).snd
        map_add' := fun x y => by
          change (g (inr (x+y))).snd = (g (inr x)).snd+(g (inr y)).snd
          rw [show (inr (x+y) : TrivSqZeroExt k V) = inr x+inr y by ext <;> simp,
            hadd,snd_add]
        map_smul' := fun r x => by
          change (g (inr (r • x))).snd = r • (g (inr x)).snd
          rw [← inl_mul_inr,map_mul,hsc]
          simp [TrivSqZeroExt.snd_mul] }
    have hinr (x : V) : g (inr x) = inr (f x) := by
      apply TrivSqZeroExt.ext
      · exact hfst (inr x)
      · rfl
    refine ⟨f,?_,?_⟩
    · change e (TrivSqZeroExt.map f).toMonoidHom = F
      apply e.symm.injective
      rw [Equiv.symm_apply_apply]
      apply MonoidHom.ext
      intro x
      change TrivSqZeroExt.map f x = g x
      have hx : x = inl x.fst+inr x.snd := by ext <;> simp
      nth_rw 1 2 [hx]
      rw [map_add,map_inl,map_inr,hadd,hsc,hinr]
    · intro f' h
      have hg := congrArg e.symm h
      change e.symm (e (TrivSqZeroExt.map f').toMonoidHom) = g at hg
      rw [Equiv.symm_apply_apply] at hg
      ext x
      have hxs := congrArg (fun q : TrivSqZeroExt k V →* TrivSqZeroExt k W =>
        (q (inr x)).snd) hg
      simpa [f] using hxs
  · rintro ⟨f,hf,-⟩
    rw [← hf]
    change let g := e.symm (e (TrivSqZeroExt.map f).toMonoidHom); _
    simp only [Equiv.symm_apply_apply]
    exact ⟨fun x y => map_add (TrivSqZeroExt.map f) x y,
      fun r => AlgHom.commutes (TrivSqZeroExt.map f) r,fun x => fst_map f x⟩
