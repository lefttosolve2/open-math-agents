import OMAStatements.S_mo_470935
import Mathlib
open CategoryTheory TrivSqZeroExt OMA.S_mo_470935 in
theorem OMA.solution : type_of% @OMA.S_mo_470935.main := by
  intro k _ V _ _ W _ _ F
  set g := (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm F with hgdef
  have hF : F = SingleObj.mapHom _ _ g := by rw [hgdef, Equiv.apply_symm_apply]
  constructor
  · rintro ⟨hadd0, halg, hfst0⟩
    have hadd : ∀ x y, g (x + y) = g x + g y := hadd0
    have hfst : ∀ x, (g x).fst = x.fst := hfst0
    have hinl : ∀ r : k, g (inl r) = inl r := by
      intro r
      have := halg r
      rwa [algebraMap_eq_inl, algebraMap_eq_inl] at this
    let f : V →ₗ[k] W :=
      { toFun := fun v => (g (inr v)).snd
        map_add' := by
          intro a b
          rw [inr_add, hadd, snd_add]
        map_smul' := by
          intro r v
          simp only [RingHom.id_apply]
          have h1 : (inr (r • v) : TrivSqZeroExt k V) = inl r * inr v := (inl_mul_inr r v).symm
          rw [h1, map_mul, hinl, snd_mul]
          simp }
    have hginr : ∀ v, g (inr v) = inr (f v) := by
      intro v
      apply TrivSqZeroExt.ext
      · rw [hfst]; simp
      · rfl
    have hg : (TrivSqZeroExt.map f).toMonoidHom = g := by
      apply MonoidHom.ext
      intro x
      show TrivSqZeroExt.map f x = g x
      conv_rhs => rw [← inl_fst_add_inr_snd_eq x]
      rw [hadd, hinl, hginr]
      apply TrivSqZeroExt.ext <;> simp
    refine ⟨f, ?_, ?_⟩
    · show SingleObj.mapHom _ _ _ = F
      rw [hg, hF]
    · intro f' hf'
      have hg' : (TrivSqZeroExt.map f').toMonoidHom = g := by
        rw [hgdef, ← hf']
        exact ((SingleObj.mapHom _ _).symm_apply_apply _).symm
      ext v
      have := congrArg (fun φ : TrivSqZeroExt k V →* TrivSqZeroExt k W => (φ (inr v)).snd) (hg'.trans hg.symm)
      simpa using this
  · rintro ⟨f, hf, _⟩
    have hg : g = (TrivSqZeroExt.map f).toMonoidHom := by
      rw [hgdef, ← hf]
      exact (SingleObj.mapHom _ _).symm_apply_apply _
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      show g (x + y) = g x + g y
      rw [hg]
      exact map_add (TrivSqZeroExt.map f) x y
    · intro r
      show g _ = _
      rw [hg]
      exact (TrivSqZeroExt.map f).commutes r
    · intro x
      show (g x).fst = x.fst
      rw [hg]
      exact fst_map f x
