import Mathlib

/-!
# Physics problem `flagged-hesse-ququart-projective-simulability`

Is the flagged Hesse POVM the most nonprojective ququart measurement?

https://lefttosolve.com/physics/p/flagged-hesse-ququart-projective-simulability

Source: G. Cobucci, R. Brinster, S. Khandelwal, H. Kampermann, D. Bruss, N. Wyderka, A. Tavakoli,
Phys. Rev. Lett. 136, 060201 (2026), arXiv:2508.03652.

## The objects

* A POVM with `N >= 1` outcomes on `C^4` is a family `E : Fin N -> Matrix (Fin 4) (Fin 4) C` of
  positive semidefinite matrices with `sum a, E a = 1`.
* At visibility `v` its depolarized effects are `D_v(E)_a = v E_a + (1 - v) Tr(E_a)/4 * 1`. For a
  POVM effect `Tr(E_a)` is a real number, so it is read here as the complex number `(E a).trace`.
* A POVM `M` is projective-simulable when it is a convex combination of projective POVMs:
  `M_a = sum j, p j * P j a` with weights `p j >= 0`, `sum j, p j = 1`, and, for each `j`, effects
  `P j a` that are hermitian idempotents (`P = P^dagger = P^2`) that annihilate each other
  (`P j a * P j b = 0` for `a != b`) and sum to the identity (`sum a, P j a = 1`). Zero projectors
  are allowed and no ordering of the outcomes is imposed.
* The ten-outcome flagged Hesse POVM `F` uses the standard basis `e_0, e_1, e_2, e_3` of `C^4`:
  with `omega = (-1 + i sqrt 3)/2` and `z_{r,k} = e_{(r+1) mod 3} - omega^k e_{(r+2) mod 3}`
  (`r, k` in `{0,1,2}`) its nine Hesse effects are `z_{r,k} z_{r,k}^dagger / 6` and its tenth
  effect is `e_3 e_3^dagger`. Outcomes `0..8` of `flaggedHesse` are the nine Hesse effects in the
  order `(r, k) = (a / 3, a % 3)`, outcome `9` is the tenth effect.

## The statement

Cobucci et al. conjecture that the flagged Hesse POVM has the smallest projective-simulability
visibility threshold among all ququart POVMs: whenever `D_v(F)` is projective-simulable, every
finite-outcome ququart POVM `E` is projective-simulable at that same visibility. That is the
implication stated below, for every `v` in `[0,1]` and every `E`.
-/

namespace OMA.Physics.flagged_hesse_ququart_projective_simulability

open Matrix

/-- A matrix on `C^4` is positive semidefinite when it is hermitian and `x^dagger A x` is a
nonnegative real number for every `x`. -/
def IsPSD (A : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ x : Fin 4 → ℂ, 0 ≤ (dotProduct (star x) (A.mulVec x)).re

/-- A POVM with `N` outcomes on `C^4`: positive semidefinite effects summing to the identity. -/
def IsPOVM (N : ℕ) (E : Fin N → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  (∀ a, IsPSD (E a)) ∧ ∑ a, E a = 1

/-- Depolarization at visibility `v`: `D_v(E)_a = v E_a + (1 - v) Tr(E_a) / 4 * 1`. -/
noncomputable def depolarize (v : ℝ) {N : ℕ} (E : Fin N → Matrix (Fin 4) (Fin 4) ℂ) :
    Fin N → Matrix (Fin 4) (Fin 4) ℂ :=
  fun a =>
    (v : ℂ) • E a + (((1 - v) / 4 : ℝ) : ℂ) • ((E a).trace • (1 : Matrix (Fin 4) (Fin 4) ℂ))

/-- Projective simulability of a finite-outcome POVM on `C^4`: a convex combination of
projective POVMs. Zero projectors are allowed. -/
def ProjectiveSimulable {N : ℕ} (M : Fin N → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∃ (L : ℕ) (_ : 0 < L) (p : Fin L → ℝ) (P : Fin L → Fin N → Matrix (Fin 4) (Fin 4) ℂ),
    (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      (∀ j a, (P j a).IsHermitian) ∧ (∀ j a, P j a * P j a = P j a) ∧
      (∀ j a b, a ≠ b → P j a * P j b = 0) ∧ (∀ j, ∑ a, P j a = 1) ∧
      (∀ a, M a = ∑ j, (p j : ℂ) • P j a)

/-- The standard basis vector `e_i` of `C^4`. -/
def stdVec (i : ℕ) : Fin 4 → ℂ := fun j => if (j : ℕ) = i then 1 else 0

/-- `omega = (-1 + i sqrt 3)/2`, a primitive cube root of unity. -/
noncomputable def omega : ℂ := (-1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2

/-- The Hesse vector `z_{r,k} = e_{(r+1) mod 3} - omega^k e_{(r+2) mod 3}`. -/
noncomputable def hesseVec (r k : ℕ) : Fin 4 → ℂ :=
  fun j => stdVec ((r + 1) % 3) j - omega ^ k * stdVec ((r + 2) % 3) j

/-- The rank-one Hesse effect `z_{r,k} z_{r,k}^dagger / 6`. -/
noncomputable def hesseEffect (r k : ℕ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 6 : ℂ) • vecMulVec (hesseVec r k) (fun j => star (hesseVec r k j))

/-- The ten-outcome flagged Hesse POVM `F`: the nine Hesse effects `z_{r,k} z_{r,k}^dagger / 6`
as outcomes `0..8`, and `e_3 e_3^dagger` as outcome `9`. -/
noncomputable def flaggedHesse (a : Fin 10) : Matrix (Fin 4) (Fin 4) ℂ :=
  if (a : ℕ) < 9 then hesseEffect ((a : ℕ) / 3) ((a : ℕ) % 3)
  else vecMulVec (stdVec 3) (fun j => star (stdVec 3 j))

/-- **The conjecture.** For every visibility `v` in `[0,1]`: if the depolarized flagged Hesse POVM
`D_v(F)` is projective-simulable, then `D_v(E)` is projective-simulable for every finite-outcome
ququart POVM `E`. In other words, the flagged Hesse POVM has the smallest projective-simulability
visibility threshold among ququart POVMs. -/
theorem main :
    ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      ProjectiveSimulable (depolarize v flaggedHesse) →
      ∀ (N : ℕ) (_ : 1 ≤ N) (E : Fin N → Matrix (Fin 4) (Fin 4) ℂ),
        IsPOVM N E → ProjectiveSimulable (depolarize v E) := by
  sorry

end OMA.Physics.flagged_hesse_ququart_projective_simulability
