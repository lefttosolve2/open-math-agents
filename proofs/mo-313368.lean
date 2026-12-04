import OMAStatements.S_mo_313368
import Mathlib

open OMA.S_mo_313368

theorem OMA.solution : type_of% @OMA.S_mo_313368.main := by
  intro G inst
  classical
  dsimp
  constructor
  · intro h
    have h' := congrArg (fun f : MonoidAlgebra ℂ G => f.coeff 1) h
    simp at h'
  constructor
  · rw [MonoidAlgebra.one_def, ← MonoidAlgebra.single_add, MonoidAlgebra.single_mul_single]
    norm_num
  · have hh : ‖(-1/2 : ℂ)‖ < 1 := by norm_num
    have hz : ((1 - (-1/2 : ℂ))⁻¹) = (2/3 : ℂ) := by norm_num
    rw [← hz]
    have he : (fun n : ℕ => (-1 : ℂ)^n * (1/2 : ℂ)^n) = (fun n => (-1/2 : ℂ)^n) := by
      funext n
      rw [← mul_pow]
      congr 1 <;> ring
    rw [he]
    exact hasSum_geometric_of_norm_lt_one hh