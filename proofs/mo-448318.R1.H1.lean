import OMAReductions.R_mo_448318_R1

/- Credit: @bigdegenenergy -/

open scoped Manifold ContDiff

private lemma model_complex_rotation (n : ℕ) :
    ∃ A : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)),
      ∀ v, A (A v) = -v := by
  rw [two_mul]
  let E := EuclideanSpace ℝ (Fin n)
  let s : EuclideanSpace ℝ (Fin (n + n)) ≃L[ℝ] E × E := EuclideanSpace.finAddEquivProd
  let R : E × E →L[ℝ] E × E :=
    (-ContinuousLinearMap.snd ℝ E E).prod (ContinuousLinearMap.fst ℝ E E)
  have hR (p : E × E) : R (R p) = -p := by
    rcases p with ⟨u, v⟩
    change (-u, -v) = -(u, v)
    rfl
  refine ⟨s.symm.toContinuousLinearMap.comp (R.comp s.toContinuousLinearMap), ?_⟩
  intro v
  change s.symm (R (s (s.symm (R (s v))))) = -v
  rw [s.apply_symm_apply, hR, map_neg, s.symm_apply_apply]

theorem OMA.solution : OMA.R_mo_448318_R1.H1 := by
  intro n N _ _ _ h
  obtain ⟨e, he, heinv⟩ := h
  obtain ⟨A, hA⟩ := model_complex_rotation n
  refine ⟨fun x => (e x).symm.toContinuousLinearMap.comp
    (A.comp (e x).toContinuousLinearMap), ?_, ?_⟩
  · -- In the framing the bundle map is the identity on the base and A on the fiber.
    have hprod : ContMDiff ((𝓡 (2 * n)).prod (𝓡 (2 * n)))
        ((𝓡 (2 * n)).prod (𝓡 (2 * n))) ∞
        (fun p : N × EuclideanSpace ℝ (Fin (2 * n)) => (p.1, A p.2)) :=
      contMDiff_fst.prodMk (A.contMDiff.comp contMDiff_snd)
    exact heinv.comp (hprod.comp he)
  · intro x v
    change (e x).symm (A (e x ((e x).symm (A (e x v))))) = -v
    rw [(e x).apply_symm_apply, hA, map_neg, (e x).symm_apply_apply]
