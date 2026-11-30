import Mathlib

/-!
# Lower bound for the discriminant in terms of the GL_2(Z)-minimal Mahler measure

Status: refuted
Source: https://mathoverflow.net/questions/242401

For a complex binary form `F(x, y) = a₀ ∏_{i=1}^d (x - α_i y)` of degree `d ≥ 2` with
nonzero discriminant `D(F)`, Mahler's measure under `A = [[a, b], [c, d]] ∈ GL_2(ℤ)` is
`M(F_A) = |a₀| ∏_{i=1}^d max(|a - α_i c|, |b - α_i d|)`, and `M₀(F) = inf_{A ∈ GL_2(ℤ)} M(F_A)`.
Mahler proved an upper bound `|D(F)| ≤ d^d M₀(F)^(2d - 2)`. The question asks whether a
similar lower bound `|D(F)| ≥ c₀(d) M₀(F)^(c₁(d))` with `c₀(d), c₁(d) > 0` holds.

The statement formalizes the conjectured lower bound, which is disproved for `d = 3` using
the family `F_ε(x, y) = x(x - y)(x - ε y)` as `ε → 0⁺`.
-/

namespace OMA.S_mo_242401

/-- Discriminant of the binary form `F(x, y) = a₀ ∏ᵢ (x - αᵢ y)`. -/
def binaryDiscriminant {d : ℕ} (a₀ : ℂ) (α : Fin d → ℂ) : ℂ :=
  a₀ ^ (2 * d - 2) *
    ∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j : Fin d => i < j), (α i - α j) ^ 2

/-- Mahler measure `M(F_A)` of the transformed binary form `F_A(x, y) = F(ax + by, cx + dy)`. -/
noncomputable def mahlerTransform {d : ℕ} (a₀ : ℂ) (α : Fin d → ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℤ) : ℝ :=
  ‖a₀‖ * ∏ i : Fin d,
    max ‖(A 0 0 : ℂ) - α i * (A 1 0 : ℂ)‖ ‖(A 0 1 : ℂ) - α i * (A 1 1 : ℂ)‖

/-- Minimal Mahler measure `M₀(F) = inf_{A ∈ GL₂(ℤ)} M(F_A)`. -/
noncomputable def minMahler {d : ℕ} (a₀ : ℂ) (α : Fin d → ℂ) : ℝ :=
  sInf {r : ℝ | ∃ A : Matrix (Fin 2) (Fin 2) ℤ,
    (A.det = 1 ∨ A.det = -1) ∧ r = mahlerTransform a₀ α A}

theorem main :
    ∀ d : ℕ, 2 ≤ d →
      ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
        ∀ (a₀ : ℂ) (α : Fin d → ℂ),
          binaryDiscriminant a₀ α ≠ 0 →
            c₀ * (minMahler a₀ α) ^ c₁ ≤ ‖binaryDiscriminant a₀ α‖ := by
  sorry

end OMA.S_mo_242401
