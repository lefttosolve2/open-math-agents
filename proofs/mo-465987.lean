import OMAStatements.S_mo_465987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_465987.main := by
  intro p p' p'' t
  show (p 0 * p' 1 - p 1 * p' 0 + t * (p 0 * p'' 1 - p 1 * p'' 0)) *
      (p 2 * p' 3 - p 3 * p' 2 + t * (p 2 * p'' 3 - p 3 * p'' 2)) -
    (p 0 * p' 2 - p 2 * p' 0 + t * (p 0 * p'' 2 - p 2 * p'' 0)) *
      (p 1 * p' 3 - p 3 * p' 1 + t * (p 1 * p'' 3 - p 3 * p'' 1)) +
    (p 0 * p' 3 - p 3 * p' 0 + t * (p 0 * p'' 3 - p 3 * p'' 0)) *
      (p 1 * p' 2 - p 2 * p' 1 + t * (p 1 * p'' 2 - p 2 * p'' 1)) = 0
  ring
