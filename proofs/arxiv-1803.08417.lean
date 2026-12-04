import OMAStatements.S_arxiv_1803_08417

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08417.main := by
  intro A R G _ _ _ _ _ _ _ _ _
  haveI hinv : Algebra.IsInvariant (FixedPoints.subalgebra A R G) R G :=
    ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  haveI : Algebra.IsIntegral (FixedPoints.subalgebra A R G) R :=
    Algebra.IsInvariant.isIntegral (FixedPoints.subalgebra A R G) R G
  haveI : Algebra.FiniteType (FixedPoints.subalgebra A R G) R :=
    Algebra.FiniteType.of_restrictScalars_finiteType A (FixedPoints.subalgebra A R G) R
  exact Algebra.IsIntegral.finite
