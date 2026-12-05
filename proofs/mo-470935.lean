import OMAStatements.S_mo_470935
import Mathlib

open CategoryTheory TrivSqZeroExt OMA.S_mo_470935 in
theorem OMA.solution : type_of% @OMA.S_mo_470935.main := by
  intro k _ V _ _ W _ _ F
  obtain ⟨g, rfl⟩ := (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).surjective F
  simp only [preservesStructure, encodedFunctor, Equiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨hadd, halg, hfst⟩
    have halg' : ∀ r : k, g (inl r) = inl r := fun r => halg r
    have hinr : ∀ v : V, (g (inr v)).fst = 0 := by
      intro v
      rw [hfst, fst_inr]
    let f : V →ₗ[k] W :=
      { toFun := fun v => (g (inr v)).snd
        map_add' := fun x y => by
          show (g (inr (x + y))).snd = (g (inr x)).snd + (g (inr y)).snd
          rw [inr_add, hadd, snd_add]
        map_smul' := fun r x => by
          show (g (inr (r • x))).snd = r • (g (inr x)).snd
          have h1 : (inr (r • x) : TrivSqZeroExt k V) = inl r * inr x := by
            rw [inl_mul_inr]
          rw [h1, map_mul, halg', snd_mul, hinr]
          simp }
    refine ⟨f, ?_, ?_⟩
    · apply MonoidHom.ext
      intro x
      show TrivSqZeroExt.map f x = g x
      apply TrivSqZeroExt.ext
      · rw [fst_map, hfst]
      · rw [snd_map]
        have h2 : g x = g (inl x.fst) + g (inr x.snd) := by
          rw [← hadd, inl_fst_add_inr_snd_eq]
        rw [h2, snd_add, halg', snd_inl, zero_add]
        rfl
    · intro f' hf'
      apply LinearMap.ext
      intro v
      have h5 : TrivSqZeroExt.map f' (inr v) = g (inr v) := DFunLike.congr_fun hf' (inr v)
      show f' v = (g (inr v)).snd
      rw [← h5, map_inr, snd_inr]
  · rintro ⟨f, hf, -⟩
    subst hf
    exact ⟨fun x y => map_add (TrivSqZeroExt.map f) x y,
      fun r => (TrivSqZeroExt.map f).commutes r, fun x => fst_map f x⟩
