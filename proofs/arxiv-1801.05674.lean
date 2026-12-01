import OMAStatements.S_arxiv_1801_05674

-- Counterexample: the field A = R = ℚ (an Artinian ring, finite over itself). Its Jacobson
-- radical is zero, so its injective dimension is ⊥, while the regular module ℚ is nonzero, so its
-- projective dimension, and hence the left global dimension, is not ⊥.

open CategoryTheory OMA.S_arxiv_1801_05674 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_05674.main) := by
  intro h
  have hA : IsArtinAlgebra ℚ ℚ := ⟨inferInstance, inferInstance⟩
  have h1 := h ℚ ℚ hA
  have hJ : Ring.jacobson ℚ = ⊥ := IsSemisimpleRing.jacobson_eq_bot ℚ
  have hz : Limits.IsZero (ModuleCat.of ℚ (↥(Ring.jacobson ℚ))) := by
    have : Subsingleton (↥(Ring.jacobson ℚ)) := by
      rw [hJ]; infer_instance
    exact ModuleCat.isZero_of_subsingleton _
  rw [(injectiveDimension_eq_bot_iff _).2 hz] at h1
  have hle : projectiveDimension (ModuleCat.of ℚ ℚ) ≤ leftGlobalDimension ℚ :=
    le_iSup (fun M : ModuleCat.{0} ℚ => projectiveDimension M) (ModuleCat.of ℚ ℚ)
  rw [← h1, le_bot_iff, projectiveDimension_eq_bot_iff] at hle
  have := (ModuleCat.of ℚ ℚ).isZero_iff_subsingleton.1 hle
  exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)
