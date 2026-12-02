import OMAStatements.S_mo_361809
import Mathlib
open OMA.S_mo_361809

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361809.main) := by
  intro h
  let f : D →⋆ₐ[ℂ] M := {
    toFun := Matrix.diagonal
    map_one' := Matrix.diagonal_one
    map_zero' := Matrix.diagonal_zero
    map_add' := fun x y => (Matrix.diagonal_add x y).symm
    map_mul' := fun x y => (Matrix.diagonal_mul_diagonal x y).symm
    commutes' := fun r => by ext i j; simp [Matrix.algebraMap_eq_diagonal]
    map_star' := fun x => by
      ext i j
      by_cases hij : i = j
      · subst j; simp [Matrix.star_eq_conjTranspose]
      · simp [Matrix.star_eq_conjTranspose, Matrix.diagonal, hij, Ne.symm hij] }
  obtain ⟨I,hI,hmap,-⟩ := h f
  obtain ⟨i,hi⟩ := hI 0
  have h1 : I 1 = {0} := hI 1
  let j : Fin 2 := if i = 0 then 1 else 0
  have hji : j ≠ i := by fin_cases i <;> decide
  let x : D := Pi.single j 1
  have hx : x ∈ I 0 := by aesop
  have hz := hmap 0 hx
  rw [h1] at hz
  change Matrix.diagonal x = 0 at hz
  have := congrArg (fun m : M => m j j) hz
  simpa [x] using this
