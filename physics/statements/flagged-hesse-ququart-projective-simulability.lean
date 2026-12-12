import Mathlib

/-!
Formal statement of the physics problem flagged-hesse-ququart-projective-simulability:
Is the flagged Hesse POVM the most nonprojective ququart measurement?
https://lefttosolve.com/physics/p/flagged-hesse-ququart-projective-simulability

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @thread3d.

The claim (their Discussion: "it is still left to prove this conjecture"): if the depolarized ten-outcome
flagged Hesse POVM `D_v(F)` on `ℂ⁴` is projective-simulable at some visibility `v ∈ [0,1]`, then `D_v(E)`
is projective-simulable for **every** finite-outcome ququart POVM `E` at that same visibility.

Conventions (from the problem's statement): effects are positive semidefinite `4×4` matrices summing to
`I₄`; `D_v(E)_a = v E_a + (1-v) (Tr E_a / 4) I₄`; a POVM `(M_a)` is projective-simulable when for some
`L`, weights `p_j ≥ 0` with `Σ p_j = 1`, and projectors `P_{j,a}` with `P_{j,a} P_{j,b} = 0` for `a ≠ b`
and `Σ_a P_{j,a} = I₄`, one has `M_a = Σ_j p_j P_{j,a}` for every `a`.
-/

namespace OMA.Physics.flagged_hesse_ququart_projective_simulability

open scoped BigOperators Matrix
open Complex

/-- `ℂ⁴`, the ququart Hilbert space, indexed by the standard basis. -/
abbrev Q4 := Fin 4

/-- Operators on `ℂ⁴`. -/
abbrev Op := Matrix Q4 Q4 ℂ

/-- Positive semidefiniteness, stated directly (avoids the version-dependent `Matrix.PosSemidef`). -/
noncomputable def PosSemi (M : Op) : Prop :=
  M.IsHermitian ∧ ∀ x : Q4 → ℂ, 0 ≤ Complex.re (∑ i, starRingEnd ℂ (x i) * (∑ j, M i j * x j))

/-- `M` is a projector: Hermitian and idempotent. -/
def IsProjector (M : Op) : Prop := M.IsHermitian ∧ M * M = M

/-- A finite-outcome POVM on `ℂ⁴`. -/
noncomputable def IsPOVM {n : ℕ} (E : Fin n → Op) : Prop :=
  (∀ a, PosSemi (E a)) ∧ (∑ a, E a) = 1

/-- The depolarized effects `D_v(E)_a = v E_a + (1-v)(Tr E_a / 4) I₄`. -/
noncomputable def depolarize (v : ℝ) {n : ℕ} (E : Fin n → Op) : Fin n → Op :=
  fun a => (v : ℂ) • E a + (((1 - v) * (E a).trace.re / 4 : ℝ) : ℂ) • (1 : Op)

/-- Projective-simulability of a finite-outcome POVM. -/
noncomputable def ProjectiveSimulable {n : ℕ} (M : Fin n → Op) : Prop :=
  ∃ (L : ℕ) (_ : 0 < L) (p : Fin L → ℝ) (P : Fin L → Fin n → Op),
    (∀ j, 0 ≤ p j) ∧
    (∑ j, p j = 1) ∧
    (∀ j a, IsProjector (P j a)) ∧
    (∀ j a b, a ≠ b → P j a * P j b = 0) ∧
    (∀ j, (∑ a, P j a) = 1) ∧
    (∀ a, M a = ∑ j, (p j : ℂ) • P j a)

/-- The standard basis vector `e_j` of `ℂ⁴`, for `j ∈ {0,1,2,3}`. -/
noncomputable def stdBasis (j : ℕ) (hj : j < 4) : Q4 → ℂ := fun i => if i = ⟨j, hj⟩ then 1 else 0

/-- `ω = (-1 + i√3)/2`, the primitive cube root of unity used in the Hesse construction. -/
noncomputable def omega3 : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℝ)) / 2

/-- The Hesse vector `z_{r,k} = e_{(r+1) mod 3} - ω^k e_{(r+2) mod 3}` in `ℂ⁴`. -/
noncomputable def zvec (r k : Fin 3) : Q4 → ℂ :=
  fun i =>
    (if i = ⟨(r.val + 1) % 3, by omega⟩ then 1 else 0) -
      omega3 ^ k.val * (if i = ⟨(r.val + 2) % 3, by omega⟩ then 1 else 0)

/-- The rank-one projector `|z⟩⟨z|`. -/
noncomputable def proj (ψ : Q4 → ℂ) : Op := fun i j => ψ i * starRingEnd ℂ (ψ j)

/-- The ten-outcome flagged Hesse POVM: nine effects `z_{r,k} z_{r,k}† / 6` plus `e₃ e₃†`. -/
noncomputable def hesse (a : Fin 10) : Op :=
  if h : a.val < 9 then
    (1 / 6 : ℂ) • proj (zvec ⟨a.val / 3, by omega⟩ ⟨a.val % 3, by omega⟩)
  else
    proj (stdBasis 3 (by omega))

/-- **The problem.** If the depolarized flagged Hesse POVM is projective-simulable at visibility `v`, then
so is the depolarization of every finite-outcome ququart POVM at that same `v`. -/
theorem main :
    ∀ (v : ℝ) (_ : 0 ≤ v) (_ : v ≤ 1),
      ProjectiveSimulable (depolarize v hesse) →
        ∀ (n : ℕ) (E : Fin n → Op), IsPOVM E → ProjectiveSimulable (depolarize v E) := by
  sorry

end OMA.Physics.flagged_hesse_ququart_projective_simulability
