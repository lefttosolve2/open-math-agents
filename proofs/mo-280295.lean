import OMAStatements.S_mo_280295
import Mathlib

-- Problem: mo-280295
-- Upstream: https://mathoverflow.net/questions/280295
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped Manifold ContDiff
open Topology Function


namespace OMA.Aux_mo_280295

theorem graph
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {M B : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace B] [ChartedSpace G B]
    {k : ℕ} {e : M → EuclideanSpace ℝ (Fin k)}
    (he : ContMDiff I (𝓡 k) ∞ e) (heEmb : IsEmbedding e)
    (heInj : ∀ x, Injective (mfderiv I (𝓡 k) e x))
    (p : M → B) (hp : ContMDiff I J ∞ p) :
    ∃ L : M → B × EuclideanSpace ℝ (Fin k),
      Prod.fst ∘ L = p ∧ Prod.snd ∘ L = e ∧
      ContMDiff I (J.prod (𝓡 k)) ∞ L ∧ IsEmbedding L ∧
      ∀ x, Injective (mfderiv I (J.prod (𝓡 k)) L x) := by
  refine ⟨fun x => (p x, e x), rfl, rfl, hp.prodMk he, ?_, ?_⟩
  · exact IsEmbedding.of_comp (hp.continuous.prodMk he.continuous) continuous_snd heEmb
  · intro x
    rw [mfderiv_prodMk (hp.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))]
    intro u v huv
    exact heInj x (congrArg Prod.snd huv)

end OMA.Aux_mo_280295

theorem OMA.solution : type_of% @OMA.S_mo_280295.main := by
  intro E F _ _ _ _ _ H G _ _ I J M B _ _ _ _ _ _
  constructor
  · intro k e he heEmb heInj
    exact OMA.Aux_mo_280295.graph he heEmb heInj
  · intro hM d
    let _ : CompactSpace M := hM
    obtain ⟨m, f, hf, hfEmb, hfInj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
    let V := EuclideanSpace ℝ (Fin m) × ℝ
    let g : M × ℝ → V := Prod.map f id
    have hg : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞ g := by
      change ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ) ∞ (Prod.map f id)
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hf.prodMap contMDiff_id
    have hgEmb : IsEmbedding g := hfEmb.isEmbedding.prodMap IsEmbedding.id
    have hgInj (x : M × ℝ) :
        Injective (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) g x) := by
      change Injective
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ) (Prod.map f id) x)
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
        mfderiv_prodMap (hf.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
      exact (hfInj x.1).prodMap injective_id
    refine ⟨m + 1, fun n hn => ?_⟩
    let k := d - 1 + n
    have hk : Module.finrank ℝ V ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
      dsimp [V]
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
        finrank_euclideanSpace_fin]
      exact hn.trans (Nat.le_add_left n (d - 1))
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hk
    let b := Module.finBasis ℝ V
    let a : V →ₗ[ℝ] EuclideanSpace ℝ (Fin k) := b.constr ℝ v
    have haInj : Injective a := b.injective_constr_of_linearIndependent hv
    let A : V →L[ℝ] EuclideanSpace ℝ (Fin k) := a.toContinuousLinearMap
    have hAEmb : IsEmbedding A :=
      (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr haInj)).isEmbedding
    have he := A.contMDiff.comp hg
    have heEmb := hAEmb.comp hgEmb
    have heInj (x : M × ℝ) :
        Injective (mfderiv (I.prod 𝓘(ℝ, ℝ)) (𝓡 k) (A ∘ g) x) := by
      rw [mfderiv_comp x A.hasMFDerivAt.mdifferentiableAt (hg.mdifferentiableAt (by simp)),
        A.hasMFDerivAt.mfderiv]
      exact haInj.comp (hgInj x)
    exact ⟨A ∘ g, he, heEmb, heInj, OMA.Aux_mo_280295.graph he heEmb heInj⟩
