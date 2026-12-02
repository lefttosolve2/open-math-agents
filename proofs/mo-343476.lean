import OMAStatements.S_mo_343476
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_343476.main := by
  exact fun F f g hm hg hb hl => tendsto_integral_of_dominated_convergence g hm hg hb hl
