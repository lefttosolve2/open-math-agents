import OMAStatements.S_mo_280295

namespace OMA.S_mo_280295.Aux
open scoped Manifold ContDiff
open Topology Function

lemma part1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    {M B : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace B] [ChartedSpace G B]
    (k : ℕ) (e : M → EuclideanSpace ℝ (Fin k))
    (he : ContMDiff I (𝓡 k) ∞ e) (hemb : IsEmbedding e)
    (himm : ∀ x, Injective (mfderiv I (𝓡 k) e x))
    (p : M → B) (hp : ContMDiff I J ∞ p) :
    ∃ L : M → B × EuclideanSpace ℝ (Fin k),
      Prod.fst ∘ L = p ∧ Prod.snd ∘ L = e ∧
      ContMDiff I (J.prod (𝓡 k)) ∞ L ∧ IsEmbedding L ∧
      ∀ x, Injective (mfderiv I (J.prod (𝓡 k)) L x) := by
  refine ⟨fun x => (p x, e x), rfl, rfl, hp.prodMk he, ?_, fun x => ?_⟩
  · exact IsEmbedding.of_comp (hp.prodMk he).continuous continuous_snd hemb
  · rw [mfderiv_prodMk (hp.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))]
    intro v w h
    exact himm x (congrArg Prod.snd h)

/-- An injective continuous linear map with a continuous linear left inverse. -/
lemma exists_T (m k : ℕ) (hk : m + 1 ≤ k) :
    ∃ (T : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k))
      (S : EuclideanSpace ℝ (Fin k) →L[ℝ] (EuclideanSpace ℝ (Fin m) × ℝ)),
      ∀ z, S (T z) = z := by
  let φ : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let ψ := EuclideanSpace.equiv (Fin k) ℝ
  let g : Fin k → Fin (m + 1) := fun i => ⟨min i.val m, by omega⟩
  let h : Fin (m + 1) → Fin k := fun j => ⟨j.val, by omega⟩
  have hgh : ∀ j, g (h j) = j := by
    intro j; ext; simp [g, h]; omega
  let T := ψ.symm.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap (LinearMap.funLeft ℝ ℝ g)).comp φ.toContinuousLinearMap)
  let S := φ.symm.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap (LinearMap.funLeft ℝ ℝ h)).comp ψ.toContinuousLinearMap)
  refine ⟨T, S, fun z => ?_⟩
  have : (LinearMap.funLeft ℝ ℝ h) ((LinearMap.funLeft ℝ ℝ g) (φ z)) = φ z := by
    funext j; simp [LinearMap.funLeft_apply, hgh]
  simp [T, S, this]

end OMA.S_mo_280295.Aux

open scoped Manifold ContDiff
open Topology Function OMA.S_mo_280295.Aux in
/-- The graph (p, e) of any Whitney embedding is again an embedding with injective differential;
for compact M, Mathlib's Whitney theorem embeds M in ℝ^m and (x,t) ↦ T(e x, t) embeds M × ℝ in ℝ^k
for every k ≥ m + 1, T a linear injection with linear left inverse. -/
theorem OMA.solution : type_of% @OMA.S_mo_280295.main := by
  intro E F _ _ _ _ _ H G _ _ I J M B _ _ _ _ _ _
  refine ⟨fun k e he hemb himm p hp => part1 I J k e he hemb himm p hp, fun hc d => ?_⟩
  obtain ⟨m, eM, hsm, hemb, himm⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  refine ⟨m + 1, fun n hn => ?_⟩
  intro k K
  obtain ⟨T, S, hST⟩ := exists_T m k (by simp only [k]; omega)
  let g : M × ℝ → EuclideanSpace ℝ (Fin m) × ℝ := fun z => (eM z.1, z.2)
  have hg : ContMDiff K 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ) ∞ g :=
    (hsm.comp contMDiff_fst).prodMk_space contMDiff_snd
  let e : M × ℝ → EuclideanSpace ℝ (Fin k) := fun z => T (g z)
  have he : ContMDiff K (𝓡 k) ∞ e := T.contMDiff.comp hg
  have hSe : ∀ z, S (e z) = g z := fun z => hST _
  have hgemb : IsEmbedding g := hemb.isEmbedding.prodMap IsEmbedding.id
  have hemb' : IsEmbedding e := by
    refine IsEmbedding.of_comp he.continuous S.continuous ?_
    have : S ∘ e = g := funext hSe
    rw [this]; exact hgemb
  have himm' : ∀ x, Injective (mfderiv K (𝓡 k) e x) := by
    intro x v w hvw
    let π1 := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp S
    let π2 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp S
    have hed : MDifferentiableAt K (𝓡 k) e x := he.mdifferentiableAt (by simp)
    have h1 : π1 ∘ e = eM ∘ Prod.fst := funext fun z => by simp [π1, hSe, g]
    have h2 : π2 ∘ e = Prod.snd := funext fun z => by simp [π2, hSe, g]
    have d1 : mfderiv K (𝓡 m) (π1 ∘ e) x = π1.comp (mfderiv K (𝓡 k) e x) := by
      rw [mfderiv_comp x π1.mdifferentiableAt hed, π1.mfderiv_eq]; rfl
    have d2 : mfderiv K 𝓘(ℝ, ℝ) (π2 ∘ e) x = π2.comp (mfderiv K (𝓡 k) e x) := by
      rw [mfderiv_comp x π2.mdifferentiableAt hed, π2.mfderiv_eq]; rfl
    have d1' : mfderiv K (𝓡 m) (eM ∘ Prod.fst) x =
        (mfderiv I (𝓡 m) eM x.1).comp
          (ContinuousLinearMap.fst ℝ (TangentSpace I x.1) (TangentSpace 𝓘(ℝ, ℝ) x.2)) := by
      rw [mfderiv_comp x (hsm.mdifferentiableAt (by simp)) mdifferentiableAt_fst, mfderiv_fst]; rfl
    have d2' : mfderiv K 𝓘(ℝ, ℝ) (Prod.snd : M × ℝ → ℝ) x =
        ContinuousLinearMap.snd ℝ (TangentSpace I x.1) (TangentSpace 𝓘(ℝ, ℝ) x.2) :=
      mfderiv_snd
    rw [h1, d1'] at d1
    rw [h2, d2'] at d2
    have a1 := congrArg (fun L => L v) d1
    have b1 := congrArg (fun L => L w) d1
    have a2 := congrArg (fun L => L v) d2
    have b2 := congrArg (fun L => L w) d2
    have c1 : (π1 ∘L mfderiv K (𝓡 k) e x) v = (π1 ∘L mfderiv K (𝓡 k) e x) w := by
      show π1 (mfderiv K (𝓡 k) e x v) = π1 (mfderiv K (𝓡 k) e x w); rw [hvw]
    have c2 : (π2 ∘L mfderiv K (𝓡 k) e x) v = (π2 ∘L mfderiv K (𝓡 k) e x) w := by
      show π2 (mfderiv K (𝓡 k) e x v) = π2 (mfderiv K (𝓡 k) e x w); rw [hvw]
    have hv1 : v.1 = w.1 := himm x.1 (a1.trans (c1.trans b1.symm))
    have hv2 : v.2 = w.2 := a2.trans (c2.trans b2.symm)
    exact Prod.ext hv1 hv2
  exact ⟨e, he, hemb', himm', fun p hp => part1 K J k e he hemb' himm' p hp⟩
