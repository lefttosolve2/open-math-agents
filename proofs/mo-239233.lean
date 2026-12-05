import OMAStatements.S_mo_239233
open OMA.S_mo_239233
open Polynomial
namespace OMAAux_S_mo_239233

theorem main_aux :
    (∀ r : ℝ, r ^ 2 = 5 → ((1 + r) / 2) ^ 2 - ((1 + r) / 2) - 1 = 0 ∧
      2 * ((1 + r) / 2) - 1 = r) ∧
    (∀ x : ZMod 2, x ^ 2 - 5 = (x + 1) ^ 2) ∧
    ((1 : ZMod 2) ^ 2 - 5 = 0 ∧ 2 * (1 : ZMod 2) = 0) ∧
    (∀ x : ZMod 2, x ^ 2 - x - 1 ≠ 0)  := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    constructor
    · linear_combination (1/4 : ℝ) * hr
    · ring
  · decide
  · decide
  · decide
end OMAAux_S_mo_239233

theorem OMA.solution : type_of% @OMA.S_mo_239233.main := by exact @OMAAux_S_mo_239233.main_aux
