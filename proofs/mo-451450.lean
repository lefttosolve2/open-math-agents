import OMAStatements.S_mo_451450
import Mathlib

open Finset Matrix

theorem OMA.solution : type_of% @OMA.S_mo_451450.main := by
  intro n
  let S := {A : Matrix (Fin n) (Fin n) ℤ | A * A.transpose = 1 ∧ A.det = 1}
  have hb (A : S) (i j : Fin n) : A.val i j ∈ Icc (-1 : ℤ) 1 := by
    have he : ∑ k, A.val i k ^ 2 = (1 : ℤ) := by
      have h := congrFun (congrFun A.property.1 i) i
      simpa [Matrix.mul_apply, Matrix.one_apply, pow_two] using h
    have hs : A.val i j ^ 2 ≤ 1 := he ▸ single_le_sum (fun k _ => sq_nonneg (A.val i k)) (mem_univ j)
    apply mem_Icc.mpr
    constructor <;> nlinarith
  let f (A : S) (i j : Fin n) : ↥(Icc (-1 : ℤ) 1) := ⟨A.val i j, hb A i j⟩
  have hf : Function.Injective f := by
    intro A B h
    apply Subtype.ext
    ext i j
    exact congrArg Subtype.val (congrFun (congrFun h i) j)
  haveI : Finite S := Finite.of_injective f hf
  exact Set.toFinite S
