import OMAStatements.S_mo_176479
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disproof of mo-176479

We disprove the joint invexity inequality using a 1-by-1 counterexample:
`n = p = q = r = 1`, `X = 1`, `y = fun _ => (1 : ℝ)`.
Taking `u = (0, 0)` (with `loss X y u = 1`) and `v = (1, fun _ => 1)`
(with `loss X y v = 0`), for any `η` with `c = (η u v).1 0 0` and `d = (η u v).2 0`,
we have `loss X y (u + t • η u v) = (1 - t ^ 2 * (c * d)) ^ 2`.
Choosing `t = 1 / (4 * |c * d| + 2) ∈ (0, 1/2]` yields
`(1 - t ^ 2 * (c * d)) ^ 2 ≥ (1 - t / 4) ^ 2 > 1 - t`, contradicting
`loss X y (u + t • η u v) ≤ t * loss X y v + (1 - t) * loss X y u = 1 - t`.
-/

open OMA.S_mo_176479

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176479.main) := by
  intro h
  let X : Matrix (Fin 1) (Fin 1) ℝ := 1
  let y : Fin 1 → ℝ := fun _ => 1
  obtain ⟨η, hη⟩ := h 1 1 1 1 (by decide) X y
  let u : Factors 1 1 := (0, 0)
  let v : Factors 1 1 := (1, fun _ => 1)
  set c : ℝ := (η u v).1 0 0
  set d : ℝ := (η u v).2 0
  set t : ℝ := 1 / (4 * |c * d| + 2)
  have hden : 0 < 4 * |c * d| + 2 := by positivity
  have ht_pos : 0 < t := by positivity
  have ht0 : 0 ≤ t := ht_pos.le
  have ht1 : t ≤ 1 := by
    rw [div_le_one hden]
    have : 0 ≤ |c * d| := abs_nonneg _
    linarith
  have hineq := hη u v t ht0 ht1
  have hloss_u : loss X y u = 1 := by
    simp [loss, X, y, u, Matrix.mulVec, dotProduct]
  have hloss_v : loss X y v = 0 := by
    simp [loss, X, y, v, Matrix.mulVec, dotProduct]
  have hloss_ut : loss X y (u + t • η u v) = (1 - t ^ 2 * (c * d)) ^ 2 := by
    simp only [loss, X, y, u, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      zero_add, one_mul, Matrix.mulVec, dotProduct, Fintype.sum_unique, Fin.default_eq_zero,
      Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, c, d]
    ring
  rw [hloss_u, hloss_v, hloss_ut] at hineq
  have hmul : t * (4 * |c * d| + 2) = 1 := by
    dsimp [t]
    exact one_div_mul_cancel hden.ne'
  have hcd_le : c * d ≤ |c * d| := le_abs_self _
  have h1 : t * (c * d) ≤ 1 / 4 := by nlinarith
  have h2 : t ^ 2 * (c * d) ≤ t / 4 := by nlinarith
  have h3 : (1 - t / 4) ^ 2 ≤ (1 - t ^ 2 * (c * d)) ^ 2 := by nlinarith
  nlinarith
