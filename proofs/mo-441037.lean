import OMAStatements.S_mo_441037
import Mathlib

open OMA.S_mo_441037

/- DISPROOF, by a non-degenerate linear SDE: mean-reverting drift A = -1, diffusion
sigma(t) = sqrt 2 (t + 1/2), which vanishes only at the single time t = -1/2, and variance
v(t) = t^2 + 1/4 > 0. Then v' = 2t = 2 A v + sigma^2 holds for all t, but at t = -1/2 the radicand
v' - 2 A v = sigma^2 equals 0, so it is not strictly positive (the correct condition is >= 0). -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441037.main) := by
  intro h
  have hd : ∀ t : ℝ, deriv (fun t : ℝ => t ^ 2 + 1 / 4) t = 2 * t := by
    intro t
    have := ((hasDerivAt_pow 2 t).add_const (1 / 4 : ℝ))
    rw [this.deriv]
    norm_num
  have key := h (fun _ => -1) (fun t => t ^ 2 + 1 / 4) (fun t => Real.sqrt 2 * (t + 1 / 2))
    (fun t => by positivity) (fun t => by
      rw [hd t, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring) (-1 / 2)
  rw [hd] at key
  norm_num at key
