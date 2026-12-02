import Mathlib

/-!
# Infinitely many planets on a line, with Newtonian gravity

Source: https://mathoverflow.net/questions/128796

Place a unit-mass planet at each integer point of the line, then move planet_0
to the point `ε` with `0 < ε < 1/2`, leaving planet_i at `i` for `i ≠ 0`. Apply
Newtonian gravity (G = 1, unit masses): the force on planet `i` from planet `j`
is `(x_j - x_i) / |x_j - x_i|^3 = sign(x_j - x_i) / (x_j - x_i)^2`, and the sum
over `j ≠ i` is absolutely convergent for the initial lattice configuration (this
is the convergence fact the source quotes).

This file formalizes the asker's main conjecture (sub-question 2 of the source):
planet_0 collides with planet_1, and that collision is the first one — no pair of
planets collides before the first time at which planet_0 meets planet_1. (The
source asks separately whether a positive amount of time passes before any
collision; that is implied here, since at `t = 0` all positions are distinct and
the first 0-1 meeting time is positive.)

Modelling choices:
* Positions `x : ℝ → ℤ → ℝ` and velocities `v : ℝ → ℤ → ℝ` are functions of time.
  The second-order ODE `x_i'' = F_i(x)` is written as the first-order system
  `x_i' = v_i`, `v_i' = F_i(x)`, in the style of other dynamics statements in
  this repository.
* `forceAt cfg i` is the Newtonian force on planet `i` for a configuration
  `cfg : ℤ → ℝ`, and `forceDefinedAt cfg i` records the hypotheses needed for it
  to be meaningful: every other planet is at a distinct point (no collision
  involving `i`) and the force sum is absolutely convergent. The source promises
  absolute convergence for the initial configuration.
* Trajectories are taken **local** on a compact interval `[0, T_max]`:
  `IsLocalTrajectory x v T_max` requires each position curve `x (·, i)` to be
  continuous on `[0, T_max]` and the ODE to hold (within `[0, T_max]`, one-sided
  at the endpoints) at every time `t ∈ [0, T_max]` and planet `i` for which the
  force is defined. The ODE is not required at a collision time, where the force
  diverges; positions are still defined there so that collisions can be witnessed.
  Local trajectories provably exist: at `t = 0` the configuration is the lattice
  with planet_0 at the non-integer point `ε`, the force sums are absolutely
  convergent and finite, and the right-hand side is smooth in a neighbourhood of
  the initial data, so the standard (per-planet) Picard–Lindelöf theorem gives a
  unique solution on some `[0, δ]`, `δ > 0`, up to the first collision. Thus the
  carrier of `IsLocalTrajectory ... ∧ initCond ...` is nonempty.
* `initCond ε x v` fixes the initial configuration and zero initial velocities:
  `x (0, 0) = ε`, `x (0, i) = i` for `i ≠ 0`, and `v (0, i) = 0` for all `i`.

Vacuity note. The conjecture is stated as an EXISTENCE of a local trajectory that
reaches the first planet_0–planet_1 meeting with no prior collision. Because local
trajectories exist (above), the statement is not vacuously true on an empty
carrier. Global (post-first-collision) well-posedness of the infinite system is not
assumed and is not needed: the statement only concerns the evolution up to the
first collision, which is the regime the source conjectures about. This is the
source's "planet_0 will collide with planet_1, and that will be the first
collision", read on the maximal pre-collision interval.
-/

namespace OMA.S_mo_128796

open Set

/-- The Newtonian force on planet `i` from a configuration `cfg`, summing the
pairwise forces `(x_j - x_i) / |x_j - x_i|^3 = sign(x_j - x_i) / (x_j - x_i)^2`
over all `j ≠ i` (G = 1, unit masses). The `j = i` term is `0`. Meaningful only
when `forceDefinedAt cfg i` holds. -/
noncomputable def forceAt (cfg : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑' j : ℤ, if j = i then (0 : ℝ) else (cfg j - cfg i) / |cfg j - cfg i| ^ 3

/-- The hypotheses needed for `forceAt cfg i` to be meaningful: no other planet
coincides with planet `i`, and the force sum is absolutely convergent. The `j`-th
summand has absolute value `1 / |x_j - x_i|^2`, which is the term summed here. -/
def forceDefinedAt (cfg : ℤ → ℝ) (i : ℤ) : Prop :=
  (∀ j : ℤ, j ≠ i → cfg j ≠ cfg i) ∧
    Summable (fun j : ℤ => if j = i then (0 : ℝ) else 1 / |cfg j - cfg i| ^ 2)

/-- `(x, v)` is a Newtonian trajectory of the infinite line of planets on the
compact interval `[0, T_max]`: `0 ≤ T_max`, each position curve `x (·, i)` is
continuous on `[0, T_max]`, and wherever the force on planet `i` is defined at a
time `t ∈ [0, T_max]`, `x_i` has derivative `v_i` and `v_i` has derivative the
force, both within `[0, T_max]` (one-sided at the endpoints). The ODE is not
enforced at collision times, where the force diverges. -/
def IsLocalTrajectory (x v : ℝ → ℤ → ℝ) (T_max : ℝ) : Prop :=
  0 ≤ T_max ∧
    (∀ i : ℤ, ContinuousOn (fun t : ℝ => x t i) (Icc 0 T_max)) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ T_max → ∀ i : ℤ,
        forceDefinedAt (x t) i →
          HasDerivWithinAt (fun s : ℝ => x s i) (v t i) (Icc 0 T_max) t ∧
            HasDerivWithinAt (fun s : ℝ => v s i) (forceAt (x t) i) (Icc 0 T_max) t

/-- The initial conditions: planet `0` starts at `ε`, every other planet `i` at
`i`, and all initial velocities are `0`. -/
def initCond (ε : ℝ) (x v : ℝ → ℤ → ℝ) : Prop :=
  x 0 0 = ε ∧ (∀ i : ℤ, i ≠ 0 → x 0 i = i) ∧ ∀ i : ℤ, v 0 i = 0

/-- A collision occurs at time `t` if two distinct planets coincide. -/
def collisionAt (x : ℝ → ℤ → ℝ) (t : ℝ) : Prop :=
  ∃ i j : ℤ, i ≠ j ∧ x t i = x t j

/-- The asker's main conjecture (source, sub-question 2): planet_0 collides with
planet_1, and this is the first collision. Formally, for every `ε ∈ (0, 1/2)`
there exist a horizon `T_max`, a first collision time `T ∈ (0, T_max]`, and a
local trajectory `(x, v)` on `[0, T_max]` with the prescribed initial data, such
that `x (T, 0) = x (T, 1)`, `T` is the first time planet_0 meets planet_1, and no
pair of planets collides at any time `t ∈ [0, T)`. Local trajectories exist
(Picard–Lindelöf up to the first collision), so the statement is not vacuously
true on an empty carrier. -/
theorem main :
    ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
      ∃ (T_max T : ℝ) (x v : ℝ → ℤ → ℝ),
        0 < T ∧ T ≤ T_max ∧
          IsLocalTrajectory x v T_max ∧ initCond ε x v ∧
            x T 0 = x T 1 ∧
              T = sInf {t : ℝ | 0 ≤ t ∧ t ≤ T_max ∧ x t 0 = x t 1} ∧
                (∀ t : ℝ, 0 ≤ t → t < T → ¬ collisionAt x t) := by
  sorry

end OMA.S_mo_128796
