import OMAStatements.S_mo_444650

open OMA.S_mo_444650
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_444650.main := by
  intro g t x y
  have hd : ∀ i j : Fin 4, derivative (pl g i j) = g i * derivative (derivative (g j)) - g j * derivative (derivative (g i)) := by
    intro i j
    simp only [pl, derivative_sub, derivative_mul]
    ring
  simp only [plq, hd]
  simp only [pl]
  simp only [eval_sub, eval_mul]
  ring
