import OMAStatements.S_mo_280295

open scoped Manifold ContDiff
open Topology Function

namespace OMA.S_mo_280295

private theorem graphLift
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (M B : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace B] [ChartedSpace G B]
    (k : ℕ) (e : M → EuclideanSpace ℝ (Fin k))
    (he : ContMDiff I (𝓡 k) ∞ e) (ht : IsEmbedding e)
    (hi : ∀ x, Injective (mfderiv I (𝓡 k) e x))
    (p : M → B) (hp : ContMDiff I J ∞ p) :
    ∃ L : M → B × EuclideanSpace ℝ (Fin k),
      Prod.fst ∘ L = p ∧ Prod.snd ∘ L = e ∧
      ContMDiff I (J.prod (𝓡 k)) ∞ L ∧ IsEmbedding L ∧
      ∀ x, Injective (mfderiv I (J.prod (𝓡 k)) L x) := by
  refine ⟨fun x => (p x, e x), rfl, rfl, hp.prodMk he, ?_, fun x => ?_⟩
  · exact IsEmbedding.of_comp (hp.prodMk he).continuous continuous_snd ht
  · rw [mfderiv_prodMk (hp.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))]
    exact fun _ _ h => hi x (congrArg Prod.snd h)

end OMA.S_mo_280295

open OMA.S_mo_280295

theorem OMA.solution : type_of% @OMA.S_mo_280295.main := by
  intro E F _ _ _ _ _ H G _ _ I J M B _ _ _ _ _ _
  refine ⟨graphLift I J M B, ?_⟩
  intro hM d
  obtain ⟨m, a, ha, ht, hi⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  refine ⟨m + 1, fun n hn => ?_⟩
  let k := d - 1 + n
  let K := I.prod 𝓘(ℝ, ℝ)
  let V := EuclideanSpace ℝ (Fin m)
  let Z := EuclideanSpace ℝ (Fin (k - (m + 1)))
  let U := EuclideanSpace ℝ (Fin k)
  -- Append the real coordinate and pad the remaining dimensions with zeros.
  let C : ((V × ℝ) × Z) ≃L[ℝ] U := ContinuousLinearEquiv.ofFinrankEq (by
    simp only [V, Z, U, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    unfold k
    omega)
  let e : M × ℝ → U := fun x => C ((a x.1, x.2), 0)
  have hs : ContMDiff K (𝓡 k) ∞ e := by
    exact C.toDiffeomorph.contMDiff.comp
      (((ha.comp contMDiff_fst).prodMk_space contMDiff_snd).prodMk_space contMDiff_const)
  -- A smooth projection recovers the product of the original embedding and the identity.
  let g : U → V × ℝ := fun y => (C.symm y).1
  have hg : ContMDiff (𝓡 k) ((𝓡 m).prod 𝓘(ℝ, ℝ)) ∞ g := by
    have h := (ContinuousLinearMap.fst ℝ (V × ℝ) Z).contMDiff
      (n := ∞) |>.comp C.symm.toDiffeomorph.contMDiff
    exact ((ContinuousLinearMap.fst ℝ V ℝ).contMDiff.comp h).prodMk
      ((ContinuousLinearMap.snd ℝ V ℝ).contMDiff.comp h)
  have recov : g ∘ e = Prod.map a (id : ℝ → ℝ) := by
    funext x
    simp [g, e, Prod.map]
  have hem : IsEmbedding e := by
    apply IsEmbedding.of_comp hs.continuous hg.continuous
    rw [recov]
    exact ht.isEmbedding.prodMap IsEmbedding.id
  have hin : ∀ x, Injective (mfderiv K (𝓡 k) e x) := by
    intro x
    have h : Injective (mfderiv K ((𝓡 m).prod 𝓘(ℝ, ℝ)) (g ∘ e) x) := by
      rw [recov, mfderiv_prodMap (ha.mdifferentiableAt (by simp)) mdifferentiableAt_id,
        mfderiv_id]
      intro u v huv
      have h₂ := congrArg Prod.snd huv
      exact Prod.ext (hi x.1 (congrArg Prod.fst huv)) h₂
    rw [mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))] at h
    exact fun _ _ huv => h (congrArg (mfderiv (𝓡 k) ((𝓡 m).prod 𝓘(ℝ, ℝ)) g (e x)) huv)
  exact ⟨e, hs, hem, hin, graphLift K J (M × ℝ) B k e hs hem hin⟩
