import Mathlib

/-! # 3x3 lemma in triangulated categories
https://mathoverflow.net/questions/379275
-/
namespace OMA.S_mo_379275
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Pretriangulated
universe v u

/-- Counterexample to the proposed implication for a given array: even with all the
shifted squares (including the anticommuting corner), the outer rows and columns
can be distinguished without the middle horizontal pair extending to a triangle. -/
theorem main : ∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [IsTriangulated C] (X : C), ¬ IsZero X →
    ∃ (T M B : Triangle C) (i : T ⟶ M) (p : M ⟶ B)
      (a : B.obj₁ ⟶ (shiftFunctor C 1).obj T.obj₁)
      (b : B.obj₂ ⟶ (shiftFunctor C 1).obj T.obj₂)
      (c : B.obj₃ ⟶ (shiftFunctor C 1).obj T.obj₃),
      B.mor₁ ≫ b = a ≫ (shiftFunctor C 1).map T.mor₁ ∧
      B.mor₂ ≫ c = b ≫ (shiftFunctor C 1).map T.mor₂ ∧
      B.mor₃ ≫ (shiftFunctor C 1).map a = -(c ≫ (shiftFunctor C 1).map T.mor₃) ∧
      Triangle.mk i.hom₁ p.hom₁ a ∈ distTriang C ∧
      Triangle.mk i.hom₂ p.hom₂ b ∈ distTriang C ∧
      Triangle.mk i.hom₃ p.hom₃ c ∈ distTriang C ∧
      T ∈ distTriang C ∧ B ∈ distTriang C ∧
      ¬ ∃ h, Triangle.mk M.mor₁ M.mor₂ h ∈ distTriang C := by sorry
end OMA.S_mo_379275
