import Mathlib

/-!
# The busy Star Guardian

Source: https://mathoverflow.net/questions/402126
Credit: @0u-Y

The main question concerns four cardinal directions. Choose the common
positive initial radius as the unit of length and the corresponding flight
time as the time unit. Stars can pass through one another without effect.
The guardian starts at the origin. A success allows any common endpoint.

Reach describes finite sequences of free flights and rides. The second
conjunct realizes every permitted displacement at exact positive speed by
two straight segments, without changing the passenger at the bend.
The third conjunct gives necessity even for arbitrary switching with
total carry times t and net carried displacements v. The free flight of
each star then takes T - t i units of time after the initial unit.
-/

namespace OMA.S_mo_402126

def wind (i : Fin 4) : ℂ := Complex.I ^ i.val

/-- A leg takes time t, optionally carrying one star. A displacement of
length at most g*t is realizable at constant speed g by taking a detour
with one turn. All other stars drift during this leg. -/
inductive Reach (g : ℝ) : ℂ → (Fin 4 → ℂ) → Prop where
  | start : Reach g 0 wind
  | empty {p : ℂ} {x : Fin 4 → ℂ} (h : Reach g p x) (t : ℝ) (ht : 0 ≤ t)
      (z : ℂ) (hz : ‖z-p‖ ≤ g*t) :
      Reach g z (fun i => x i + t * wind i)
  | carry {p : ℂ} {x : Fin 4 → ℂ} (h : Reach g p x) (k : Fin 4) (hp : x k = p)
      (t : ℝ) (ht : 0 ≤ t) (z : ℂ) (hz : ‖z-p‖ ≤ g*t) :
      Reach g z (fun i => if i = k then z else x i + t * wind i)

theorem main :
    (∀ g : ℝ, (∃ p z : ℂ, Reach g p (fun _ => z)) ↔ 3 < g) ∧
    (∀ (g t : ℝ) (p z : ℂ), 0 < g → 0 ≤ t → ‖z-p‖ ≤ g*t →
      ∃ (u : ℝ) (w : ℂ), 0 ≤ u ∧ u ≤ t ∧ ‖w-p‖ = g*u ∧ ‖z-w‖ = g*(t-u)) ∧
    (∀ g T : ℝ, 0 ≤ g → 0 ≤ T → ∀ t : Fin 4 → ℝ, (∑ i, t i) ≤ T →
      ∀ v : Fin 4 → ℂ, (∀ i, ‖v i‖ ≤ g * t i) → ∀ z : ℂ,
      (∀ i, z = ((1 + T - t i : ℝ) : ℂ) * wind i + v i) → 3 < g) := by
  sorry

end OMA.S_mo_402126
