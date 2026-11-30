import OMAStatements.S_mo_406682
import Mathlib

open OMA.S_mo_406682

theorem OMA.solution : type_of% @OMA.S_mo_406682.main := by
  intro p
  set a0 := (p 0).1
  set b0 := (p 0).2
  set a1 := (p 1).1
  set b1 := (p 1).2
  set a2 := (p 2).1
  set b2 := (p 2).2
  set a3 := (p 3).1
  set b3 := (p 3).2
  set gx := (a0 + a1 + a2 + a3) / 4 with hgx
  set gy := (b0 + b1 + b2 + b3) / 4 with hgy
  set ux1 := (a0 + a1) / 2 - gx
  set uy1 := (b0 + b1) / 2 - gy
  set ux2 := (a0 + a2) / 2 - gx
  set uy2 := (b0 + b2) / 2 - gy
  set ux3 := (a0 + a3) / 2 - gx
  set uy3 := (b0 + b3) / 2 - gy
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![ux1 ^ 2, ux1 * uy1, uy1 ^ 2, 1; ux2 ^ 2, ux2 * uy2, uy2 ^ 2, 1;
       ux3 ^ 2, ux3 * uy3, uy3 ^ 2, 1; 0, 0, 0, 0]
  have hdet : M.det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero 3
    intro j; fin_cases j <;> simp [M]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  have e2 := congrFun hv 2
  simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2
  refine ⟨![v 0, v 1, v 2, -2 * v 0 * gx - v 1 * gy, -v 1 * gx - 2 * v 2 * gy,
      v 3 + v 0 * gx ^ 2 + v 1 * gx * gy + v 2 * gy ^ 2], ?_, ?_⟩
  · intro h
    apply hv0
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h5 := congrFun h 5
    simp at h0 h1 h2 h5
    ext k; fin_cases k <;> simp <;> [exact h0; exact h1; exact h2; (rw [h0, h1, h2] at h5; linarith)]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [conicVal] <;> simp <;>
      first
      | linear_combination e0
      | linear_combination e1
      | linear_combination e2
