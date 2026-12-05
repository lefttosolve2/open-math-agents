import OMAStatements.S_mo_245331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245331.main := by
  open Matrix in
  intro h
  let a : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]
  let c := a * star a + 1
  let d : Matrix (Fin 2) (Fin 2) ℂ := !![1/2,0;0,1]
  have hL : d * c = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [d,c,a,mul_apply,vecMul,dotProduct,star_apply,Fin.sum_univ_two,one_apply,conjTranspose_apply]
  have hInv : c⁻¹ = d := inv_eq_left_inv hL
  have hu : IsUnit c := (isUnit_iff_exists_inv').2 ⟨d,hL⟩
  have he := h a hu
  change fromBlocks (c⁻¹ * (a * star a)) (c⁻¹ * a) (c⁻¹ * star a) c⁻¹ *
      fromBlocks (c⁻¹ * (a * star a)) (c⁻¹ * a) (c⁻¹ * star a) c⁻¹ =
      fromBlocks (c⁻¹ * (a * star a)) (c⁻¹ * a) (c⁻¹ * star a) c⁻¹ at he
  rw [hInv,fromBlocks_multiply] at he
  have hc := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ =>
    M (Sum.inl 0) (Sum.inl 0)) he
  norm_num [a,d,mul_apply,vecMul,dotProduct,star_apply,Fin.sum_univ_two,conjTranspose_apply] at hc
  norm_num [a,Matrix.vecHead,vecMul,dotProduct,star_apply,Fin.sum_univ_two] at hc
