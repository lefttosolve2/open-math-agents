import OMAStatements.S_mo_28925
import Mathlib

open scoped Matrix ComplexOrder in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_28925.main) := by
  intro h
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := !![1/2, 1/2; 1/2, 1/2]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![7/10, 7/10; -1/10, -1/10]
  have hP : Pᴴ * P = P := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ : Qᴴ * Q = Q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num
  have hPP : P * P = Pᴴ * P := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hQQ : Q * Q = Bᴴ * B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, B, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat, map_neg] <;> norm_num
  have psdP : P.PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self P; rwa [hP] at this
  have psdQ : Q.PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self Q; rwa [hQ] at this
  have key := h 2 P B P Q psdP hPP psdQ hQQ
  simp [OMA.S_mo_28925.hs2, P, Q, B, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat, map_neg] at key
  norm_num at key
