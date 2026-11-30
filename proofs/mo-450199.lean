import OMAStatements.S_mo_450199
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Problem: a comparison function in Cieliebak's C⁰ bound (MathOverflow 450199)
-- Upstream: formal-conjectures statements/mo-450199.lean (declaration OMA.S_mo_450199.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Counterexample μ = 1, ν = 0, s₁ = 0, s₂ = 2: v(s) = s - s²/2, v'' = -1, and at s = 1
-- (-Δ - μ) v = 1 - 1/2 = 1/2 < 1 = μ.

namespace OMA.P450199

open OMA.S_mo_450199

theorem v_eq : v 1 0 0 2 = fun s => -(1 / 2) * s ^ 2 + s := by
  funext s; simp only [v]; ring

theorem d1 (s : ℝ) : HasDerivAt (fun s : ℝ => -(1 / 2) * s ^ 2 + s) (-s + 1) s := by
  have h := ((hasDerivAt_pow 2 s).const_mul (-(1 / 2 : ℝ))).add (hasDerivAt_id s)
  exact h.congr_deriv (by norm_num; ring)

theorem d2 (s : ℝ) : HasDerivAt (fun s : ℝ => -s + 1) (-1) s :=
  (hasDerivAt_id s).neg.add_const 1

end OMA.P450199

open OMA.S_mo_450199 OMA.P450199 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450199.main) := by
  intro h
  have h1 := h 1 0 0 2 one_pos le_rfl (by norm_num) 1 ⟨by norm_num, by norm_num⟩
  have e1 : deriv (v 1 0 0 2) = fun s => -s + 1 := by
    rw [v_eq]; funext s; exact (d1 s).deriv
  rw [e1, (d2 1).deriv, v_eq] at h1
  norm_num at h1
