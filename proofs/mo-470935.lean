import OMAStatements.S_mo_470935
import Mathlib

/-!
Write g for the monoid hom encoded by F. Since `SingleObj.mapHom` is an equivalence,
`encodedFunctor f = F` means `map f = g`. If g is additive, unital on scalars and keeps the
first component, then f v := (g (inr v)).snd is linear (inr (r • v) = inl r * inr v) and
g = map f by splitting x = inl x.fst + inr x.snd; uniqueness follows by evaluating at inr v.
Conversely map f is an algebra hom preserving the first component.
-/

open OMA.S_mo_470935 in
open TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_470935.main := by
  intro k _ V _ _ W _ _ F
  have hiff : ∀ f : V →ₗ[k] W, OMA.S_mo_470935.encodedFunctor f = F ↔
      (TrivSqZeroExt.map f).toMonoidHom =
        (CategoryTheory.SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm F :=
    fun _ => (Equiv.eq_symm_apply _).symm
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    set g := (CategoryTheory.SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm F with hg
    have hinl : ∀ r : k, g (inl r) = inl r := fun r => h2 r
    let f : V →ₗ[k] W :=
      { toFun := fun v => (g (inr v)).snd
        map_add' := fun x y => by
          show (g (inr (x + y))).snd = (g (inr x)).snd + (g (inr y)).snd
          rw [inr_add, h1, snd_add]
        map_smul' := fun r v => by
          show (g (inr (r • v))).snd = r • (g (inr v)).snd
          rw [← inl_mul_inr, map_mul, hinl, snd_mul, fst_inl, snd_inl, smul_zero, add_zero] }
    have hgf : g = (TrivSqZeroExt.map f).toMonoidHom := by
      refine MonoidHom.ext fun x => ?_
      apply TrivSqZeroExt.ext
      · rw [h3]
        exact (fst_map f x).symm
      · conv_lhs => rw [← inl_fst_add_inr_snd_eq x]
        rw [h1, snd_add, hinl, snd_inl, zero_add]
        exact (snd_map f x).symm
    refine ⟨f, (hiff f).2 hgf.symm, fun f' hf' => ?_⟩
    have h' := (hiff f').1 hf'
    refine LinearMap.ext fun v => ?_
    have e1 : (TrivSqZeroExt.map f' (inr v)).snd = (TrivSqZeroExt.map f (inr v)).snd :=
      congrArg (fun φ : TrivSqZeroExt k V →* TrivSqZeroExt k W => (φ (inr v)).snd) (h'.trans hgf)
    rw [TrivSqZeroExt.map_inr, TrivSqZeroExt.map_inr, snd_inr, snd_inr] at e1
    exact e1
  · rintro ⟨f, hf, -⟩
    have h' := (hiff f).1 hf
    unfold OMA.S_mo_470935.preservesStructure
    intro g
    have hg : g = (TrivSqZeroExt.map f).toMonoidHom := h'.symm
    rw [hg]
    exact ⟨fun x y => map_add (TrivSqZeroExt.map f) x y, fun r => (TrivSqZeroExt.map f).commutes r,
      fun x => fst_map f x⟩
