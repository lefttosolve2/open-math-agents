import OMAStatements.S_mo_318757
import Mathlib

/-!
If `q v + q (J v) ≤ 0`, nonnegativity forces `q v = 0` and `q (J v) = 0`, so `v` and `J v`
lie in `L`; total reality then gives `v = 0`, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_318757.main := by
  intro E _ _ J L q hpos hq hL v hv
  by_contra hc
  rw [not_lt] at hc
  have h1 : q v = 0 := le_antisymm (by linarith [hpos (J v)]) (hpos v)
  have h2 : q (J v) = 0 := le_antisymm (by linarith [hpos v]) (hpos (J v))
  exact hv (hL v ((hq v).1 h1) ((hq (J v)).1 h2))
