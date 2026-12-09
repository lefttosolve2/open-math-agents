import Mathlib

namespace OMA.S_mo_424795

/-!
MathOverflow 424795: Expected minimal distance of eigenvalues (2×2 Hermitian / GUE level repulsion)
https://mathoverflow.net/questions/424795

For any `2 × 2` complex Hermitian matrix
`M(a, b, c, d) = !![(a : ℂ), (b : ℂ) + (c : ℂ) * Complex.I; (b : ℂ) - (c : ℂ) * Complex.I, (d : ℂ)]`
with `a, b, c, d : ℝ`, its two real eigenvalues `l₁ ≤ l₂` satisfy:
1. Characteristic polynomial factorization: for all `z : ℂ`,
   `((z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M(a, b, c, d)).det) = (z - l₁) * (z - l₂)`.
2. Exact eigenvalue gap formula (Wigner–von Neumann level repulsion):
   `(l₂ - l₁) ^ 2 = (a - d) ^ 2 + 4 * (b ^ 2 + c ^ 2)`.
3. Codimension-3 coincidence locus: `l₁ = l₂ ↔ a = d ∧ b = 0 ∧ c = 0`.
-/

noncomputable def herm2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), (b : ℂ) + (c : ℂ) * Complex.I;
     (b : ℂ) - (c : ℂ) * Complex.I, (d : ℂ)]

theorem main (a b c d : ℝ) :
    ∃ l₁ l₂ : ℝ,
      l₁ ≤ l₂ ∧
      (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - herm2 a b c d).det =
        (z - (l₁ : ℂ)) * (z - (l₂ : ℂ))) ∧
      (l₂ - l₁) ^ 2 = (a - d) ^ 2 + 4 * (b ^ 2 + c ^ 2) ∧
      (l₁ = l₂ ↔ a = d ∧ b = 0 ∧ c = 0) := by
  sorry

end OMA.S_mo_424795
