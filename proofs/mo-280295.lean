import OMAStatements.S_mo_280295

open OMA.S_mo_280295
open scoped Manifold ContDiff
open Topology Function

namespace OMA.P_mo_280295

lemma graph_lift
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    {M B : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace B] [ChartedSpace G B]
    (k : ℕ) (e : M → EuclideanSpace ℝ (Fin k))
    (he_diff : ContMDiff I (𝓡 k) ∞ e) (he_emb : IsEmbedding e)
    (he_inj : ∀ x, Injective (mfderiv I (𝓡 k) e x))
    (p : M → B) (hp_diff : ContMDiff I J ∞ p) :
    ∃ L : M → B × EuclideanSpace ℝ (Fin k),
      Prod.fst ∘ L = p ∧ Prod.snd ∘ L = e ∧
      ContMDiff I (J.prod (𝓡 k)) ∞ L ∧ IsEmbedding L ∧
      ∀ x, Injective (mfderiv I (J.prod (𝓡 k)) L x) := by
  refine ⟨fun x => (p x, e x), rfl, rfl, hp_diff.prodMk he_diff, ?_, ?_⟩
  · refine ⟨?_, fun x y h => he_emb.injective (congrArg Prod.snd h)⟩
    exact IsInducing.of_comp (hp_diff.continuous.prodMk he_diff.continuous)
      continuous_snd he_emb.isInducing
  · intro x
    have hL : MDifferentiableAt I (J.prod (𝓡 k)) (fun x => (p x, e x)) x :=
      (hp_diff.prodMk he_diff).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (I := I) (I' := J.prod (𝓡 k)) (I'' := 𝓡 k) x
      (mdifferentiableAt_snd (I := J) (I' := 𝓡 k)) hL
    have heq : Prod.snd ∘ (fun y => (p y, e y)) = e := rfl
    rw [heq] at hcomp
    have h1 : Injective ((mfderiv (J.prod (𝓡 k)) (𝓡 k) Prod.snd (p x, e x)).comp
        (mfderiv I (J.prod (𝓡 k)) (fun x => (p x, e x)) x)) := by
      rw [← hcomp]
      exact he_inj x
    exact Function.Injective.of_comp (f := mfderiv (J.prod (𝓡 k)) (𝓡 k) Prod.snd (p x, e x)) h1

noncomputable def embedLeft {m k : ℕ} (hm : m < k) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin k => if h : i.val < m then v ⟨i.val, h⟩ else 0)
      map_add' := fun v w => by
        ext i
        by_cases h : i.val < m <;> simp [h]
      map_smul' := fun c v => by
        ext i
        by_cases h : i.val < m <;> simp [h] }

noncomputable def embedRight {m k : ℕ} (hm : m < k) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => WithLp.toLp 2 (fun i : Fin k => if i.val = m then t else 0)
      map_add' := fun a b => by
        ext i
        by_cases h : i.val = m <;> simp [h]
      map_smul' := fun c a => by
        ext i
        by_cases h : i.val = m <;> simp [h] }

noncomputable def projLeft {m k : ℕ} (hm : m < k) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 (fun j : Fin m => w ⟨j.val, lt_trans j.isLt hm⟩)
      map_add' := fun v w => by ext j; simp
      map_smul' := fun c v => by ext j; simp }

noncomputable def projRight {m k : ℕ} (hm : m < k) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w ⟨m, hm⟩
      map_add' := fun v w => by simp
      map_smul' := fun c v => by simp }

lemma projLeft_embed {m k : ℕ} (hm : m < k) (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    projLeft hm (embedLeft hm v + embedRight hm t) = v := by
  ext j
  have hj : j.val < m := j.isLt
  have hjne : j.val ≠ m := ne_of_lt hj
  simp [projLeft, embedLeft, embedRight, hj, hjne]

lemma projRight_embed {m k : ℕ} (hm : m < k) (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    projRight hm (embedLeft hm v + embedRight hm t) = t := by
  have hlt : ¬ (m < m) := lt_irrefl m
  change (embedLeft hm v + embedRight hm t) ⟨m, hm⟩ = t
  simp [embedLeft, embedRight, hlt]

end OMA.P_mo_280295

theorem OMA.solution : type_of% @OMA.S_mo_280295.main := by
  intro E F _ _ _ _ _ H G _ _ I J M B _ _ _ _ _ _
  refine ⟨fun k e he_diff he_emb he_inj p hp_diff =>
      OMA.P_mo_280295.graph_lift I J k e he_diff he_emb he_inj p hp_diff, ?_⟩
  intro hComp d
  obtain ⟨m, e₀, he₀_diff, he₀_cemb, he₀_inj⟩ :=
    exists_embedding_euclidean_of_compact (I := I) (M := M)
  refine ⟨m + 1, fun n hn => ?_⟩
  dsimp only
  set k := d - 1 + n
  set K := I.prod 𝓘(ℝ, ℝ)
  have hm : m < k := by omega
  let e : M × ℝ → EuclideanSpace ℝ (Fin k) :=
    fun x => OMA.P_mo_280295.embedLeft hm (e₀ x.1) + OMA.P_mo_280295.embedRight hm x.2
  have he_diff : ContMDiff K (𝓡 k) ∞ e := by
    have h1 : ContMDiff K (𝓡 k) ∞ (fun x : M × ℝ => OMA.P_mo_280295.embedLeft hm (e₀ x.1)) :=
      (OMA.P_mo_280295.embedLeft hm).contMDiff.comp (he₀_diff.comp contMDiff_fst)
    have h2 : ContMDiff K (𝓡 k) ∞ (fun x : M × ℝ => OMA.P_mo_280295.embedRight hm x.2) :=
      (OMA.P_mo_280295.embedRight hm).contMDiff.comp contMDiff_snd
    exact h1.add h2
  have he_emb : IsEmbedding e := by
    let φ : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin k) :=
      fun p => OMA.P_mo_280295.embedLeft hm p.1 + OMA.P_mo_280295.embedRight hm p.2
    let ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m) × ℝ :=
      fun w => (OMA.P_mo_280295.projLeft hm w, OMA.P_mo_280295.projRight hm w)
    have hψφ : ψ ∘ φ = id := by
      funext ⟨v, t⟩
      exact Prod.ext (OMA.P_mo_280295.projLeft_embed hm v t)
        (OMA.P_mo_280295.projRight_embed hm v t)
    have hφ_cont : Continuous φ :=
      ((OMA.P_mo_280295.embedLeft hm).continuous.comp continuous_fst).add
        ((OMA.P_mo_280295.embedRight hm).continuous.comp continuous_snd)
    have hψ_cont : Continuous ψ :=
      (OMA.P_mo_280295.projLeft hm).continuous.prodMk (OMA.P_mo_280295.projRight hm).continuous
    have hφ_emb : IsEmbedding φ := by
      refine ⟨?_, Function.LeftInverse.injective (g := ψ) (fun p => congrFun hψφ p)⟩
      exact IsInducing.of_comp hφ_cont hψ_cont (by rw [hψφ]; exact IsInducing.id)
    exact hφ_emb.comp (he₀_cemb.isEmbedding.prodMap IsEmbedding.id)
  have he_inj : ∀ x, Injective (mfderiv K (𝓡 k) e x) := by
    intro x
    rw [injective_iff_map_eq_zero]
    intro v hv
    have he_mdiff : MDifferentiableAt K (𝓡 k) e x := he_diff.mdifferentiableAt (by simp)
    have h1 : (mfderiv K (𝓡 m) (e₀ ∘ Prod.fst) x) v = 0 := by
      have hfun : OMA.P_mo_280295.projLeft hm ∘ e = e₀ ∘ Prod.fst := by
        funext y
        exact OMA.P_mo_280295.projLeft_embed hm (e₀ y.1) y.2
      rw [← hfun]
      have hcomp := mfderiv_comp (I := K) (I' := 𝓡 k) (I'' := 𝓡 m) x
        (OMA.P_mo_280295.projLeft hm).differentiableAt.mdifferentiableAt he_mdiff
      rw [hcomp, ContinuousLinearMap.comp_apply, hv, map_zero]
    have hv1 : v.1 = 0 := by
      have hcomp := mfderiv_comp (I := K) (I' := I) (I'' := 𝓡 m) x
        (he₀_diff.mdifferentiableAt (by simp)) (mdifferentiableAt_fst (I := I) (I' := 𝓘(ℝ, ℝ)))
      rw [hcomp, mfderiv_fst] at h1
      exact (injective_iff_map_eq_zero _).mp (he₀_inj x.1) v.1 h1
    have hv2 : v.2 = 0 := by
      have hfun : OMA.P_mo_280295.projRight hm ∘ e = Prod.snd := by
        funext y
        exact OMA.P_mo_280295.projRight_embed hm (e₀ y.1) y.2
      have h2 : (mfderiv K 𝓘(ℝ, ℝ) Prod.snd x) v = 0 := by
        rw [← hfun]
        have hcomp := mfderiv_comp (I := K) (I' := 𝓡 k) (I'' := 𝓘(ℝ, ℝ)) x
          (OMA.P_mo_280295.projRight hm).differentiableAt.mdifferentiableAt he_mdiff
        rw [hcomp, ContinuousLinearMap.comp_apply, hv, map_zero]
      rw [mfderiv_snd] at h2
      exact h2
    exact Prod.ext hv1 hv2
  exact ⟨e, he_diff, he_emb, he_inj, fun p hp_diff =>
    OMA.P_mo_280295.graph_lift K J k e he_diff he_emb he_inj p hp_diff⟩
