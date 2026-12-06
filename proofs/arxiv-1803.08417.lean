import OMAStatements.S_arxiv_1803_08417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08417.main := by
  intro A R G _ _ _ _ _ _ _ _ _
  have : Algebra.IsInvariant (FixedPoints.subalgebra A R G) R G :=
    ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have : Algebra.IsIntegral (FixedPoints.subalgebra A R G) R :=
    Algebra.IsInvariant.isIntegral (FixedPoints.subalgebra A R G) R G
  have : Algebra.FiniteType (FixedPoints.subalgebra A R G) R :=
    Algebra.FiniteType.of_restrictScalars_finiteType A (FixedPoints.subalgebra A R G) R
  exact Algebra.IsIntegral.finite
