import OMAStatements.S_mo_470935

/-!
# Categorification of vector spaces via augmented one-object categories

We prove `OMA.S_mo_470935.main`: for any field `k`, vector spaces `V, W`, and
functor `F : SingleObj (TrivSqZeroExt k V) ⥤ SingleObj (TrivSqZeroExt k W)`,
`preservesStructure F` holds if and only if `F = encodedFunctor f` for a
unique `k`-linear map `f : V →ₗ[k] W`.
-/

open CategoryTheory TrivSqZeroExt OMA.S_mo_470935

namespace OMA.P_mo_470935

private lemma fst_algebraMap {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (r : k) : (algebraMap k (TrivSqZeroExt k V) r).fst = r := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp

private lemma snd_algebraMap {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (r : k) : (algebraMap k (TrivSqZeroExt k V) r).snd = 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp

private lemma inr_smul_eq {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (r : k) (v : V) :
    (inr (r • v) : TrivSqZeroExt k V) = algebraMap k (TrivSqZeroExt k V) r * inr v := by
  ext <;> simp [fst_algebraMap]

private lemma decomp {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (x : TrivSqZeroExt k V) :
    x = algebraMap k (TrivSqZeroExt k V) x.fst + inr x.snd := by
  ext <;> simp [fst_algebraMap, snd_algebraMap]

private lemma fst_map {k : Type*} [Field k]
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (x : TrivSqZeroExt k V) :
    (TrivSqZeroExt.map f x).fst = x.fst := by
  rw [decomp x, map_add, AlgHom.commutes]
  simp [TrivSqZeroExt.map, fst_algebraMap]

end OMA.P_mo_470935

/-- Proof of `OMA.S_mo_470935.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_470935.main := by
  intro k _ V _ _ W _ _ F
  let g : TrivSqZeroExt k V →* TrivSqZeroExt k W :=
    (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm F
  constructor
  · intro hg
    rcases hg with ⟨hg_add, hg_alg, hg_fst⟩
    let f : V →ₗ[k] W :=
      { toFun := fun v => (g (inr v)).snd
        map_add' := fun v₁ v₂ => by
          rw [inr_add, hg_add, snd_add]
        map_smul' := fun r v => by
          have hmul : g (inr (r • v)) = algebraMap k (TrivSqZeroExt k W) r * g (inr v) := by
            rw [OMA.P_mo_470935.inr_smul_eq, map_mul, hg_alg]
          have hfst : (g (inr v)).fst = 0 := by
            simpa using hg_fst (inr v)
          have hsnd := congrArg TrivSqZeroExt.snd hmul
          simpa [snd_mul, hfst, OMA.P_mo_470935.fst_algebraMap] using hsnd }
    refine ⟨f, ?_, ?_⟩
    · apply (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm.injective
      change (TrivSqZeroExt.map f).toMonoidHom = g
      ext x
      · change (TrivSqZeroExt.map f x).fst = (g x).fst
        rw [OMA.P_mo_470935.fst_map, hg_fst]
      · change (TrivSqZeroExt.map f x).snd = (g x).snd
        rw [OMA.P_mo_470935.decomp x, map_add, hg_add, snd_add, snd_add]
        have h1 : (TrivSqZeroExt.map f (algebraMap k (TrivSqZeroExt k V) x.fst)).snd =
            (g (algebraMap k (TrivSqZeroExt k V) x.fst)).snd := by
          rw [AlgHom.commutes, hg_alg]
        have h2 : (TrivSqZeroExt.map f (inr x.snd)).snd = (g (inr x.snd)).snd := by
          simp [TrivSqZeroExt.map, f]
        rw [h1, h2]
    · intro f' hf'
      have hmap : (TrivSqZeroExt.map f').toMonoidHom = g := by
        have := congrArg (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm hf'
        simpa [encodedFunctor, g] using this
      ext v
      have hv := congrArg (fun φ : TrivSqZeroExt k V →* TrivSqZeroExt k W => (φ (inr v)).snd) hmap
      simpa [TrivSqZeroExt.map, f] using hv
  · rintro ⟨f, rfl, _⟩
    have hmap : (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm
        (encodedFunctor f) = (TrivSqZeroExt.map f).toMonoidHom := by
      simp [encodedFunctor]
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      rw [hmap]
      exact (TrivSqZeroExt.map f).map_add x y
    · intro r
      rw [hmap]
      exact (TrivSqZeroExt.map f).commutes r
    · intro x
      rw [hmap]
      exact OMA.P_mo_470935.fst_map f x
