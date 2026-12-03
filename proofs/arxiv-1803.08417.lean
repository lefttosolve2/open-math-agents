import OMAStatements.S_arxiv_1803_08417
import Mathlib

/-!
The ring is integral over the fixed subalgebra of a finite group (Mathlib's
`Algebra.IsInvariant.isIntegral`), and it is of finite type over it because it is of finite type
over the base ring. An integral algebra of finite type is a finite module.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08417.main := by
  intro A R G _ _ _ _ _ _ _ _ _
  have hinv : Algebra.IsInvariant (FixedPoints.subalgebra A R G) R G :=
    ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have hint : Algebra.IsIntegral (FixedPoints.subalgebra A R G) R :=
    Algebra.IsInvariant.isIntegral (FixedPoints.subalgebra A R G) R G
  have hft : Algebra.FiniteType (FixedPoints.subalgebra A R G) R :=
    Algebra.FiniteType.of_restrictScalars_finiteType A (FixedPoints.subalgebra A R G) R
  exact Algebra.IsIntegral.finite
