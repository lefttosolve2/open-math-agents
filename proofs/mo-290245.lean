import OMAStatements.S_mo_290245
import Mathlib

-- Credit: @Oceanswave

/-!
Disproof of `mo-290245`: taking `A = 1`, `B = 1`, `C = 0`, `D = 0`, `E = 0`, `F = 1`, `G = 1`,
`y₀ = 1` at `x = 0`, we have `B ≠ D`, the parameter condition holds (`1 - 1 = 0`), the denominator
is `1 ≠ 0`, and `line 1 1 0 1 x = -x + 1` has derivative `-1` at `0`, whereas the right-hand side
of the ODE evaluates to `1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290245.main) := by
  intro h
  have h0 := h 1 1 0 0 0 1 1 1 (by norm_num) (by norm_num) 0
    (by norm_num [OMA.S_mo_290245.line])
  have hline : OMA.S_mo_290245.line 1 1 0 1 = fun x : ℝ => -x + 1 := by
    funext x
    unfold OMA.S_mo_290245.line
    ring
  have hd : deriv (OMA.S_mo_290245.line 1 1 0 1) 0 = -1 := by
    rw [hline]
    exact ((hasDerivAt_id' (0 : ℝ)).fun_neg.add_const (1 : ℝ)).deriv
  rw [hd, hline] at h0
  norm_num at h0
