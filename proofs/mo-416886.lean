import OMAStatements.S_mo_416886

namespace OMA.S_mo_416886

open Topology ContinuousLinearMap

private lemma representation_mul {G E : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : G →* (E ≃L[ℝ] E)) (g h : G) (X : E) :
    A (g * h) X = A g (A h X) := by rw [map_mul]; rfl

private lemma projection_fiber {G E : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : Subgroup G) (A : G →* (E ≃L[ℝ] E)) (p q : G × E) :
    projection K A p = projection K A q ↔
      ∃ k : K, q = (p.1 * (k : G), A (k : G)⁻¹ p.2) := by
  rcases p with ⟨g,X⟩
  rcases q with ⟨h,Y⟩
  constructor
  · intro hp
    rcases Prod.mk.inj hp with ⟨hbase, hfib⟩
    let k : K := ⟨g⁻¹ * h, QuotientGroup.eq.mp hbase⟩
    have hgk : g * (k : G) = h := mul_inv_cancel_left _ _
    have hy : Y = A (k : G)⁻¹ X := by
      apply (A (k : G)).injective
      rw [← representation_mul, mul_inv_cancel, map_one]
      change A (k : G) Y = X
      apply (A g).injective
      change A g X = A h Y at hfib
      rw [← representation_mul, hgk]
      exact hfib.symm
    exact ⟨k, Prod.ext hgk.symm hy⟩
  · rintro ⟨k, hk⟩
    rw [hk]
    refine Prod.ext ?_ ?_
    · exact QuotientGroup.eq.mpr (by simp [k.property])
    · change A g X = A (g * (k : G)) (A (k : G)⁻¹ X)
      rw [representation_mul, ← representation_mul A (k : G), mul_inv_cancel, map_one]
      rfl

private lemma projection_openQuotient {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Subgroup G) (A : G →* (E ≃L[ℝ] E))
    (hA : Continuous (fun p : G × E => A p.1 p.2)) :
    IsOpenQuotientMap (projection K A) := by
  let twist : G × E ≃ₜ G × E := {
    toFun := fun p => (p.1, A p.1 p.2)
    invFun := fun p => (p.1, A p.1⁻¹ p.2)
    left_inv := fun p => by
      refine Prod.ext ?_ ?_
      · rfl
      · change A p.1⁻¹ (A p.1 p.2) = p.2
        rw [← representation_mul, inv_mul_cancel, map_one]
        rfl
    right_inv := fun p => by
      refine Prod.ext ?_ ?_
      · rfl
      · change A p.1 (A p.1⁻¹ p.2) = p.2
        rw [← representation_mul, mul_inv_cancel, map_one]
        rfl
    continuous_toFun := continuous_fst.prodMk hA
    continuous_invFun := continuous_fst.prodMk <| hA.comp <|
      continuous_fst.inv.prodMk continuous_snd }
  exact ((QuotientGroup.isOpenQuotientMap_mk (N := K)).prodMap
    (IsOpenQuotientMap.id (X := E))).comp twist.isOpenQuotientMap

private lemma projectionDerivative_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] F)
    (T : E ≃L[ℝ] E) (D : E →L[ℝ] (E →L[ℝ] E)) (X : E) (p : E × E) :
    projectionDerivative B T D X p = (B p.1, T (p.2 + D p.1 X)) := rfl

private lemma derivative_formula {G E F : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Subgroup G)
    (A : G →* (E ≃L[ℝ] E)) (g : G) (X : E) (e : E → G) (he : e 0 = 1)
    (c : (G ⧸ K) → F) (B : E →L[ℝ] F) (hB : HasFDerivAt (fun u => c (g * e u : G)) B 0)
    (D : E →L[ℝ] (E →L[ℝ] E)) (hD : HasFDerivAt (chartAdjoint A e) D 0) :
    HasFDerivAt (fun p : E × E =>
      (c (projection K A (g * e p.1, p.2)).1, (projection K A (g * e p.1, p.2)).2))
      (projectionDerivative B (A g) D X) (0, X) := by
  let p : E × E := (0, X)
  have hfst : HasFDerivAt (@Prod.fst E E) (fst ℝ E E) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt (@Prod.snd E E) (snd ℝ E E) p := hasFDerivAt_snd
  have hDc := hD.comp p hfst
  have hA0 : chartAdjoint A e (0 : E) = ContinuousLinearMap.id ℝ E := by
    rw [chartAdjoint, he, map_one]
    rfl
  have hEv := hDc.clm_apply hsnd
  have hcoef : ((chartAdjoint A e ∘ Prod.fst) p).comp (snd ℝ E E) +
        (D.comp (fst ℝ E E)).flip p.2 = (snd ℝ E E) + (D.flip X).comp (fst ℝ E E) := by
    apply ContinuousLinearMap.ext
    intro q
    simp [p, hA0]
  have hEval : HasFDerivAt (fun q : E × E => chartAdjoint A e q.1 q.2)
      ((snd ℝ E E) + (D.flip X).comp (fst ℝ E E)) p := by
    rw [hcoef] at hEv
    exact hEv
  have hs := (A g).toContinuousLinearMap.hasFDerivAt.comp p hEval
  have h := (hB.comp p hfst).prodMk hs
  simpa only [projection, representation_mul, chartAdjoint, Function.comp_def] using! h

end OMA.S_mo_416886

open OMA.S_mo_416886 in
theorem OMA.solution : type_of% @OMA.S_mo_416886.main := by
  constructor
  · intro G E _ _ _ _ _ K A
    exact ⟨projection_fiber K A, projection_openQuotient K A⟩
  · intro G E F _ _ _ _ _ K A g X e he c B hB honto D hD
    dsimp only
    refine ⟨derivative_formula K A g X e he c B hB D hD, ?_, ?_, ?_⟩
    · rintro ⟨y,w⟩
      obtain ⟨u,hu⟩ := honto y
      refine ⟨(u, (A g).symm w - D u X), ?_⟩
      rw [projectionDerivative_apply, sub_add_cancel, ContinuousLinearEquiv.apply_symm_apply, hu]
    · intro p
      rw [projectionDerivative_apply, Prod.ext_iff]
      change (B p.1 = 0 ∧ A g (p.2 + D p.1 X) = 0) ↔ _
      rw [← (A g).map_zero, (A g).injective.eq_iff, add_eq_zero_iff_eq_neg]
      rfl
    · refine ⟨B.toLinearMap.quotKerEquivOfSurjective honto, ?_⟩
      intro p
      rw [projectionDerivative_apply]
      exact Prod.ext (B.toLinearMap.quotKerEquivOfSurjective_symm_apply honto p.1) rfl
