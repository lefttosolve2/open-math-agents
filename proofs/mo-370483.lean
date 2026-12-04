import OMAStatements.S_mo_370483
import Mathlib

open OMA.S_mo_370483

theorem OMA.solution : type_of% @OMA.S_mo_370483.main := by
  let g : ℤ × ℤ →+* (Fin 2 → ℤ) :=
    { toFun := fun z => ![z.1, z.2]
      map_one' := by ext i; fin_cases i <;> rfl
      map_zero' := by ext i; fin_cases i <;> rfl
      map_mul' := by intro x y; ext i; fin_cases i <;> rfl
      map_add' := by intro x y; ext i; fin_cases i <;> rfl }
  let f := (Matrix.diagonalRingHom (n := Fin 2) (α := ℤ)).comp g
  refine ⟨RingCat.of (Matrix (Fin 2) (Fin 2) ℤ), f, ?_⟩
  rintro ⟨B, C, e, he⟩
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
  have hc : f (1, 0) * M = M * f (1, 0) := by
    apply e.injective
    rw [map_mul, map_mul, he]
    ext <;> simp
  have hp := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℤ => T 0 1) hc
  norm_num [f, g, M, Matrix.mul_apply, Fin.sum_univ_two] at hp
