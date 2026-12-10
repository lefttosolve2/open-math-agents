import Mathlib

/-!
Formal statement of the physics problem flagged-hesse-ququart-projective-simulability:
Is the flagged Hesse POVM the most nonprojective ququart measurement?
https://lefttosolve.com/physics/p/flagged-hesse-ququart-projective-simulability

A POVM with outcomes indexed by a finite type `ι` on `ℂ^4` is a family of positive
semidefinite `4 × 4` matrices summing to the identity. At visibility `v` its depolarized
effects are `D_v(E)_a = v E_a + (1 - v) (Tr E_a / 4) I_4`. A POVM is projective-simulable
if it is a convex combination of projective measurements (each `P_{j,a}` a projector, the
`P_{j,a}` mutually orthogonal at fixed `j`, and `∑_a P_{j,a} = I`).

The flagged Hesse POVM is the ten-outcome POVM made of the nine Hesse effects
`z_{r,k} z_{r,k}† / 6`, with `z_{r,k} = e_{(r+1) mod 3} - ω^k e_{(r+2) mod 3}` and
`ω = (-1 + i √3)/2`, plus the tenth effect `e_3 e_3†`.

The question: if the depolarized flagged Hesse POVM is projective-simulable at some
visibility `v ∈ [0,1]`, must the depolarized version of every finite-outcome ququart POVM
be projective-simulable at that same visibility?

Written by @PetrouilFan.
-/

namespace OMA.Physics.flagged_hesse_ququart_projective_simulability

open scoped Matrix

/-- Positive semidefiniteness over `ℂ` (Mathlib has no `PartialOrder` on `ℂ`):
Hermitian and with a nonnegative expectation on every vector. -/
def IsPSD (M : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  M.conjTranspose = M ∧ ∀ x : Fin 4 → ℂ, 0 ≤ (dotProduct (star x) (M.mulVec x)).re

/-- A POVM on `ℂ^4`: positive semidefinite effects summing to the identity. -/
def IsPOVM {ι : Type*} [Fintype ι] (E : ι → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  (∀ a, IsPSD (E a)) ∧ ∑ a, E a = 1

/-- Depolarization of a POVM at visibility `v`. -/
noncomputable def depolarize {ι : Type*} [Fintype ι] (v : ℝ) (E : ι → Matrix (Fin 4) (Fin 4) ℂ)
    (a : ι) : Matrix (Fin 4) (Fin 4) ℂ :=
  (v : ℂ) • E a +
    (((1 - v : ℝ) : ℂ) * (Matrix.trace (E a) / 4)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

/-- An orthogonal projector. -/
def IsProjector (P : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  P.conjTranspose = P ∧ P * P = P

/-- Projective simulability at visibility `v`: the depolarized POVM is a convex
combination of projective measurements. -/
def IsProjectiveSimulable {ι : Type*} [Fintype ι] (v : ℝ)
    (E : ι → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∃ (L : ℕ) (_ : 1 ≤ L) (p : Fin L → ℝ) (P : ι → Fin L → Matrix (Fin 4) (Fin 4) ℂ),
    (∀ l, 0 ≤ p l) ∧ (∑ l, p l = 1) ∧
    (∀ a l, IsProjector (P a l)) ∧
    (∀ a b l, a ≠ b → P a l * P b l = 0) ∧
    (∀ l, ∑ a, P a l = 1) ∧
    (∀ a, depolarize v E a = ∑ l, (p l : ℂ) • P a l)

/-- `ω = (-1 + i √3)/2`, the primitive cube root of unity. -/
noncomputable def omega : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- The standard basis vector `e_i` of `ℂ^4`. -/
def basisVec (i : Fin 4) : Fin 4 → ℂ := fun j => if j = i then 1 else 0

/-- The index `(r + d) mod 3`, seen as a basis index in `{0,1,2} ⊂ {0,1,2,3}`. -/
def idx3 (r : Fin 3) (d : ℕ) : Fin 4 :=
  ⟨(r.val + d) % 3, by
    have h := Nat.mod_lt (r.val + d) (by norm_num : 0 < 3)
    omega⟩

/-- The Hesse vector `z_{r,k} = e_{(r+1) mod 3} - ω^k e_{(r+2) mod 3}`. -/
noncomputable def zVec (r k : Fin 3) : Fin 4 → ℂ :=
  fun i => basisVec (idx3 r 1) i - omega ^ k.val * basisVec (idx3 r 2) i

/-- One of the nine Hesse effects `z z†/6`. -/
noncomputable def hesse (a : Fin 9) : Matrix (Fin 4) (Fin 4) ℂ :=
  let r : Fin 3 := ⟨a.val / 3, by have := a.isLt; omega⟩
  let k : Fin 3 := ⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩
  fun i j => zVec r k i * star (zVec r k j) / 6

/-- The tenth effect `e_3 e_3†`. -/
def e3e3 : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => basisVec ⟨3, by norm_num⟩ i * star (basisVec ⟨3, by norm_num⟩ j)

/-- The ten-outcome flagged Hesse POVM: nine Hesse effects and `e_3 e_3†`. -/
noncomputable def flaggedHesse : (Fin 9 ⊕ Unit) → Matrix (Fin 4) (Fin 4) ℂ :=
  fun a => match a with
    | Sum.inl b => hesse b
    | Sum.inr _ => e3e3

/-- If the depolarized flagged Hesse POVM is projective-simulable at some visibility
`v ∈ [0,1]`, then so is the depolarized version of every finite-outcome ququart POVM. -/
def main : Prop :=
  ∀ (v : ℝ), 0 ≤ v → v ≤ 1 →
    IsProjectiveSimulable v flaggedHesse →
    ∀ (ι : Type) [Fintype ι] (E : ι → Matrix (Fin 4) (Fin 4) ℂ),
      IsPOVM E → IsProjectiveSimulable v E

end OMA.Physics.flagged_hesse_ququart_projective_simulability
