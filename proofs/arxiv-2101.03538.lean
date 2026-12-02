import OMAStatements.S_arxiv_2101_03538
import Mathlib

namespace OMA.S_arxiv_2101_03538

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

private def matG : M2 := !![0, 1; 1, 0]
private def matT : M2 := !![1, 0; 0, 2]
private def matTinv : M2 := !![1, 0; 0, (2 : ℂ)⁻¹]
private def matP : M2 := !![1, 1; 1, 1]

private def genMap : Generator 2 → M2
  | .loop false => matT
  | .loop true => matTinv
  | .crossing (.braid _ _) => matG
  | .crossing (.singular _) => matP

private noncomputable def freeHom : Free 2 →ₐ[ℂ] M2 :=
  FreeAlgebra.lift ℂ genMap

private lemma freeHom_rel {x y : Free 2} (h : Relations (1 : ℂˣ) 2 x y) :
    freeHom x = freeHom y := by
  cases h with
  | tInv b =>
    cases b <;>
    · simp only [freeHom, t, map_mul, map_one, FreeAlgebra.lift_ι_apply, genMap,
        matT, matTinv]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply]
  | gInv i b =>
    cases b <;>
    · simp only [freeHom, g, map_mul, map_one, FreeAlgebra.lift_ι_apply, genMap, matG]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply]
  | gFar i j h =>
    exfalso; rcases h with h | h <;> omega
  | braid i j h =>
    exfalso; rcases h with h | h <;> omega
  | pFar i j h =>
    exfalso; rcases h with h | h <;> omega
  | gPFar i j h =>
    exfalso; rcases h with h | h <;> omega
  | gPSame i =>
    simp only [freeHom, g, p, map_mul, FreeAlgebra.lift_ι_apply, genMap, matG, matP]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  | mixed i j h =>
    exfalso; rcases h with h | h <;> omega
  | tGFar i h =>
    exfalso; omega
  | tPFar i h =>
    exfalso; omega
  | tBraid i h =>
    simp only [freeHom, t, g, map_mul, FreeAlgebra.lift_ι_apply, genMap, matT, matG]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  | tMixed i h =>
    simp only [freeHom, t, g, p, map_mul, FreeAlgebra.lift_ι_apply, genMap, matT, matG, matP]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  | quadratic i =>
    simp only [freeHom, g, map_mul, FreeAlgebra.lift_ι_apply, genMap,
      matG, Units.val_one, sub_self, map_zero, zero_mul, zero_add, map_one]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply]

private noncomputable def heckeHom : Hecke (1 : ℂˣ) 2 →ₐ[ℂ] M2 :=
  RingQuot.liftAlgHom ℂ ⟨freeHom, fun _ _ h => freeHom_rel h⟩

private lemma heckeHom_word (w : List (Generator 2)) :
    heckeHom (word (1 : ℂˣ) w) = (w.map genMap).prod := by
  simp only [word, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, heckeHom, RingQuot.liftAlgHom_mkAlgHom_apply, freeHom,
    FreeAlgebra.lift_ι_apply]

private def EqualCols (M : M2) : Prop := ∀ i : Fin 2, M i 0 = M i 1

private lemma equalCols_P : EqualCols matP := by
  intro i; fin_cases i <;> rfl

private lemma equalCols_mul_left {X M : M2} (hM : EqualCols M) : EqualCols (X * M) := by
  intro i
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hM 0, hM 1]

private lemma equalCols_mul_crossing {M : M2} (hM : EqualCols M) (c : Crossing 2) :
    EqualCols (M * genMap (.crossing c)) := by
  cases c with
  | braid _ _ =>
    intro i
    simp only [genMap, matG, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one, zero_add, add_zero]
    exact (hM i).symm
  | singular _ =>
    exact equalCols_mul_left equalCols_P

private lemma equalCols_mul_crossings :
    ∀ (w : List (Crossing 2)) (M : M2), EqualCols M →
      EqualCols (M * ((w.map Generator.crossing).map genMap).prod)
  | [], M, hM => by simpa using hM
  | c :: ws, M, hM => by
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    exact equalCols_mul_crossings ws (M * genMap (.crossing c)) (equalCols_mul_crossing hM c)

private lemma equalCols_crossings_pos :
    ∀ (w : List (Crossing 2)), 1 ≤ (w.map crossingDegree).sum →
      EqualCols ((w.map Generator.crossing).map genMap).prod
  | [], h => by simp at h
  | c :: ws, h => by
    cases c with
    | braid _ _ =>
      simp only [List.map_cons, crossingDegree, List.sum_cons, zero_add] at h
      simp only [List.map_cons, List.prod_cons]
      exact equalCols_mul_left (equalCols_crossings_pos ws h)
    | singular _ =>
      simp only [List.map_cons, List.prod_cons]
      exact equalCols_mul_crossings ws matP equalCols_P

private noncomputable def eqColsSubmodule : Submodule ℂ (Hecke (1 : ℂˣ) 2) where
  carrier := {v | EqualCols (heckeHom v)}
  add_mem' ha hb i := by simp only [map_add, Matrix.add_apply, ha i, hb i]
  zero_mem' i := by simp
  smul_mem' c x hx i := by simp only [map_smul, Matrix.smul_apply, hx i]

private lemma typeA_le_eqCols : typeA (1 : ℂˣ) 2 1 ≤ eqColsSubmodule := by
  rw [typeA, Submodule.span_le]
  rintro v ⟨w, hw, rfl⟩
  show EqualCols (heckeHom (word (1 : ℂˣ) (w.map Generator.crossing)))
  rw [heckeHom_word]
  exact equalCols_crossings_pos w (by omega)

private lemma candidates_le_eqCols :
    Submodule.span ℂ (candidates (1 : ℂˣ) 2 1 false) ≤ eqColsSubmodule := by
  rw [Submodule.span_le]
  rintro v ⟨ks, a, _, ha, rfl⟩
  show EqualCols (heckeHom (_ * a))
  rw [map_mul]
  exact equalCols_mul_left (typeA_le_eqCols ha)

end OMA.S_arxiv_2101_03538

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2101_03538.main) := by
  intro H
  have hEq := H (1 : ℂˣ) 2 1 (by omega) false
  let w0 : List (OMA.S_arxiv_2101_03538.Generator 2) :=
    [.crossing (.singular ⟨0, by omega⟩), .loop false]
  have hmem : OMA.S_arxiv_2101_03538.word (1 : ℂˣ) w0 ∈
      OMA.S_arxiv_2101_03538.component (1 : ℂˣ) 2 1 := by
    apply Submodule.subset_span
    refine ⟨w0, ?_, rfl⟩
    simp [w0, OMA.S_arxiv_2101_03538.degree, OMA.S_arxiv_2101_03538.crossingDegree]
  rw [← hEq] at hmem
  have heqCols : OMA.S_arxiv_2101_03538.EqualCols
      (OMA.S_arxiv_2101_03538.heckeHom (OMA.S_arxiv_2101_03538.word (1 : ℂˣ) w0)) :=
    OMA.S_arxiv_2101_03538.candidates_le_eqCols hmem
  have h0 := heqCols 0
  rw [OMA.S_arxiv_2101_03538.heckeHom_word] at h0
  simp only [w0, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    OMA.S_arxiv_2101_03538.genMap, OMA.S_arxiv_2101_03538.matP, OMA.S_arxiv_2101_03538.matT,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  norm_num at h0
