import OMAStatements.S_mo_290245
import Mathlib

/-!
# Disproof of MO 290245

We disprove `OMA.S_mo_290245.main` at parameters `A = 1`, `B = 1`, `C = 0`, `D = 0`, `E = 0`,
`F = 0`, `G = 1`, `y₀ = 0`, and `x = 0`. Both `B ≠ D` (`1 ≠ 0`) and the algebraic condition hold,
`line 1 1 0 0` simplifies to `x ↦ -x` with derivative `-1` at `0`, while the denominator at `0` is
`1 ≠ 0` and the right-hand side evaluates to `0 ≠ -1`.
-/

namespace OMA.P_mo_290245

open OMA.S_mo_290245

private lemma disproof_aux : ¬ (type_of% @OMA.S_mo_290245.main) := by
  intro h
  have h1 := h 1 1 0 0 0 0 1 0 (by norm_num) (by norm_num) 0 (by
    dsimp [line]
    norm_num)
  have hline : line 1 1 0 0 = fun x : ℝ => -x := by
    funext x
    dsimp [line]
    ring
  have hderiv : deriv (line 1 1 0 0) 0 = -1 := by
    rw [hline]
    exact (hasDerivAt_id (0 : ℝ)).neg.deriv
  rw [hderiv] at h1
  dsimp [line] at h1
  norm_num at h1

end OMA.P_mo_290245

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290245.main) := OMA.P_mo_290245.disproof_aux
