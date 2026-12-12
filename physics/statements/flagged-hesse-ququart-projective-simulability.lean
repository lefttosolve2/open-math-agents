import Mathlib

/-!
Formal statement of the physics problem flagged-hesse-ququart-projective-simulability: Is the flagged Hesse POVM the ququart POVM with the smallest projective-simulability visibility threshold?
https://lefttosolve.com/physics/p/flagged-hesse-ququart-projective-simulability
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices:
* Qubit/ququart state space `Matrix (Fin 4) (Fin 4) ℂ`; `I4` is `1`.
* `depolarize v E` is `D_v(E)_a = v E a + (1-v) (Tr E a / 4) I4`, entrywise with the complex
  trace `Matrix.trace`.
* A POVM is a family `E : Fin L → Matrix (Fin 4) (Fin 4) ℂ` (`L` outcomes) of positive
  semidefinite matrices summing to the identity.
* Projective-simulable: there are `L' : ℕ`, weights `p : Fin L' → ℝ` nonnegative summing to one,
  and projectors `P : Fin L' → Fin L → Matrix (Fin 4) (Fin 4) ℂ` (Hermitian, idempotent,
  orthogonal for different outcomes, summing to the identity for each `j`), with
  `M a = ∑ j, p j • P j a`.
* The flagged Hesse POVM `F` has ten outcomes: nine Hesse effects `z_{r,k} z_{r,k}†/6` with
  `z_{r,k} = e_{(r+1)%3} - ω^k e_{(r+2)%3}`, `ω = (-1 + i√3)/2`, and the tenth effect `e3 e3†`
  (the basis is `e0 e1 e2 e3` of `Fin 4`).
* The threshold of a POVM: the smallest `v` for which `D_v(E)` is projective-simulable
  (`Threshold`, a minimum over the set of such `v`; existence is part of the question's content).
* The question: if `D_v(F)` is projective-simulable for some `v`, must `D_v(E)` be
  projective-simulable for every finite-outcome ququart POVM `E` at that same `v`?
-/

namespace OMA.Physics.flagged_hesse_ququart_projective_simulability

open scoped BigOperators ComplexOrder
open Matrix

/-- A POVM with `L` outcomes on a ququart. -/
def IsPOVM {L : ℕ} (E : Fin L → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ ∑ a, E a = 1

/-- The depolarized POVM `D_v(E)`. -/
noncomputable def depolarize {L : ℕ} (v : ℝ) (E : Fin L → Matrix (Fin 4) (Fin 4) ℂ) :
    Fin L → Matrix (Fin 4) (Fin 4) ℂ :=
  fun a => (v : ℂ) • E a + (((1 - v : ℝ) : ℂ) * ((E a).trace / 4)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

/-- A projective-simulable POVM: a convex combination of projective measurements. -/
def ProjectiveSimulable {L : ℕ} (M : Fin L → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∃ (L' : ℕ) (p : Fin L' → ℝ) (P : Fin L' → Fin L → Matrix (Fin 4) (Fin 4) ℂ),
    (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
    (∀ j a, (P j a).IsHermitian ∧ P j a * P j a = P j a) ∧
    (∀ j a b, a ≠ b → P j a * P j b = 0) ∧
    (∀ j, ∑ a, P j a = 1) ∧
    (∀ a, M a = ∑ j, (p j : ℂ) • P j a)

/-- The projective-simulability threshold of a POVM: the smallest `v ∈ [0,1]` with `D_v(E)`
projective-simulable. -/
noncomputable def Threshold {L : ℕ} (E : Fin L → Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  sInf {v : ℝ | 0 ≤ v ∧ v ≤ 1 ∧ ProjectiveSimulable (depolarize v E)}

/-- The standard basis of the ququart space. -/
noncomputable def e (i : Fin 4) : Fin 4 → ℂ := fun j => if j = i then 1 else 0

/-- `ω = (-1 + i√3)/2`. -/
noncomputable def ω : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- `z_{r,k} = e_{(r+1)%3} - ω^k e_{(r+2)%3}`. -/
noncomputable def z (r k : Fin 3) : Fin 4 → ℂ :=
  fun i => (if i = ⟨(r.val + 1) % 3, by omega⟩ then 1 else 0) -
    ω ^ (k.val : ℕ) * (if i = ⟨(r.val + 2) % 3, by omega⟩ then 1 else 0)

/-- The rank-one operator `z z†`. -/
noncomputable def rankOne (z : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ := fun i j => z i * star (z j)

/-- The ten-outcome flagged Hesse POVM: nine Hesse effects `z_{r,k} z_{r,k}†/6` and `e3 e3†`. -/
noncomputable def flaggedHesse : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun a => if h : a.val < 9 then
    (1 / 6 : ℂ) • rankOne (z ⟨a.val / 3, by omega⟩ ⟨a.val % 3, by omega⟩)
  else rankOne (e 3)

/-- The question: if `D_v(F)` is projective-simulable for some `v`, must `D_v(E)` be
projective-simulable for every finite-outcome ququart POVM `E` at that same `v`? -/
theorem main :
    (∀ v : ℝ, 0 ≤ v → v ≤ 1 → ProjectiveSimulable (depolarize v flaggedHesse) →
      ∀ (L : ℕ) (E : Fin L → Matrix (Fin 4) (Fin 4) ℂ), IsPOVM E →
        ProjectiveSimulable (depolarize v E)) ∨
    ¬ (∀ v : ℝ, 0 ≤ v → v ≤ 1 → ProjectiveSimulable (depolarize v flaggedHesse) →
      ∀ (L : ℕ) (E : Fin L → Matrix (Fin 4) (Fin 4) ℂ), IsPOVM E →
        ProjectiveSimulable (depolarize v E)) := by
  sorry

end OMA.Physics.flagged_hesse_ququart_projective_simulability
