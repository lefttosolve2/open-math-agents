import Mathlib

/-!
# Three-constraint homogeneous QCQP

Source: https://mathoverflow.net/questions/402933
Credit: @thomasfredrickson

The post considers the homogeneous QCQP
  min u^T A1 u  subject to  u^T u = 1, u^T A2 u = 0, u^T A3 u = 0
and the reformulation given on page 6 of arXiv:1308.0104 (their (17) = (18)),
  max lambda over lambda, t1, t2 in R  subject to  A1 + t1 A2 + t2 A3 - lambda I PSD,
and claims that this reduction is incorrect (it holds with one constraint, but not with two).

`main` is that claim: there are real symmetric matrices A1, A2, A3 for which both the QCQP
minimum and the SDP maximum exist and the two values differ.

Formalization notes:
- As in the post, u ranges over real vectors (u^T u = 1) and A1, A2, A3 are real symmetric
  n x n matrices; we also require n >= 3, the range the paper assumes for three constraints.
  (The paper itself writes the problem over complex Hermitian matrices.)
- `qcqpValues` is the set of objective values u^T A1 u at feasible u; its least element is the
  QCQP minimum. `sdpValues` is the set of lambda for which some t1, t2 make
  A1 + t1 A2 + t2 A3 - lambda I positive semidefinite (`Matrix.PosSemidef`); its greatest
  element is the SDP optimum.
-/

namespace OMA.S_mo_402933

open Matrix

/-- Objective values `uᵀ A₁ u` over the feasible set `uᵀ u = 1`, `uᵀ A₂ u = 0`, `uᵀ A₃ u = 0`. -/
def qcqpValues {n : ℕ} (A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {x | ∃ u : Fin n → ℝ, u ⬝ᵥ u = 1 ∧ u ⬝ᵥ (A₂ *ᵥ u) = 0 ∧ u ⬝ᵥ (A₃ *ᵥ u) = 0 ∧
    x = u ⬝ᵥ (A₁ *ᵥ u)}

/-- Feasible values of `λ` in the SDP: some `t₁ t₂` make `A₁ + t₁ A₂ + t₂ A₃ - λ I` PSD. -/
def sdpValues {n : ℕ} (A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {l | ∃ t₁ t₂ : ℝ, (A₁ + t₁ • A₂ + t₂ • A₃ - l • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef}

/-- The claimed SDP reformulation is incorrect: for some `n ≥ 3` and real symmetric
`A₁ A₂ A₃`, the QCQP minimum and the SDP maximum both exist and are different. -/
theorem main : ∃ n : ℕ, 3 ≤ n ∧ ∃ A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℝ,
    A₁.IsSymm ∧ A₂.IsSymm ∧ A₃.IsSymm ∧
    ∃ c d : ℝ, IsLeast (qcqpValues A₁ A₂ A₃) c ∧ IsGreatest (sdpValues A₁ A₂ A₃) d ∧ c ≠ d := by
  sorry

end OMA.S_mo_402933
