import OMAStatements.S_mo_379275
import Mathlib
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

theorem OMA.solution : type_of% @OMA.S_mo_379275.main := by
  intro C _ _ _ _ _ _ _ X hX
  let B := contractibleTriangle X
  let T := Triangle.mk (0 : B.obj₃ ⟶ X) (𝟙 X) 0
  let M := Triangle.mk (biprod.lift (𝟙 X) (𝟙 X)) (biprod.fst : X ⊞ X ⟶ X) 0
  let i : T ⟶ M := {
    hom₁ := 0
    hom₂ := biprod.inl
    hom₃ := 𝟙 X
    comm₁ := by apply (isZero_zero C).eq_of_src
    comm₂ := by change 𝟙 X ≫ 𝟙 X = biprod.inl ≫ biprod.fst; simp
    comm₃ := by simp [T,M,Triangle.mk] }
  let p : M ⟶ B := {
    hom₁ := 𝟙 X
    hom₂ := biprod.snd
    hom₃ := 0
    comm₁ := by change biprod.lift _ _ ≫ biprod.snd = 𝟙 X ≫ 𝟙 X; simp
    comm₂ := by apply (isZero_zero C).eq_of_tgt
    comm₃ := by simp [M,B,contractibleTriangle,Triangle.mk]; exact zero_comp.symm }
  refine ⟨T, M, B, i, p, 0, 0, 0, by simp, by simp, by simp, contractible_distinguished₁ X, binaryBiproductTriangle_distinguished X X, contractible_distinguished X, contractible_distinguished₁ X, contractible_distinguished X, ?_⟩
  rintro ⟨h, hh⟩
  have hz := comp_distTriang_mor_zero₁₂ _ hh
  change biprod.lift (𝟙 X) (𝟙 X) ≫ biprod.fst = 0 at hz
  apply hX
  apply (IsZero.iff_id_eq_zero X).2
  simpa using hz
