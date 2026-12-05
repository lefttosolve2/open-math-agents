import OMAStatements.S_mo_159296
open OMA.S_mo_159296
namespace OMAAux_S_mo_159296

theorem main_aux : ∀ n : ℕ, ∃ a b : ℕ, b ^ 2 * a = n ∧ Squarefree a  := by
  intro n
  exact Nat.sq_mul_squarefree n
end OMAAux_S_mo_159296

theorem OMA.solution : type_of% @OMA.S_mo_159296.main := by exact @OMAAux_S_mo_159296.main_aux
