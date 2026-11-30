import Mathlib

/-!
# Eigenpairs at the invaded equilibrium

Chloé Colson, Faustino Sánchez-Garduño, Helen M. Byrne, Philip K. Maini,
and Tommaso Lorenzi, *Travelling-wave analysis of a model of tumour invasion
with degenerate, cross-dependent diffusion*, Section 3.1, equations (3.1)–(3.2).
https://arxiv.org/abs/2107.11106

The Jacobian of the desingularised system at (1, 0, 0) has the three
displayed eigenpairs. The first eigenvalue is negative and the other
two are positive. The three eigenvectors form a basis, as witnessed
by the nonzero determinant of the matrix with these vectors as columns.
-/

namespace OMA.S_arxiv_2107_11106

open Matrix

theorem main : ∀ c κ : ℝ, 0 < c → 0 < κ →
    let s := Real.sqrt (c ^ 2 + 4)
    let J : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, -c, 0; 0, 0, κ / c]
    let l₁ := (-c - s) / 2
    let l₂ := (-c + s) / 2
    let l₃ := κ / c
    let v₁ : Fin 3 → ℝ := ![(c - s) / 2, 1, 0]
    let v₂ : Fin 3 → ℝ := ![(c + s) / 2, 1, 0]
    let v₃ : Fin 3 → ℝ := ![0, 0, 1]
    J *ᵥ v₁ = l₁ • v₁ ∧ J *ᵥ v₂ = l₂ • v₂ ∧ J *ᵥ v₃ = l₃ • v₃ ∧
    Matrix.det !![(c - s) / 2, (c + s) / 2, 0; 1, 1, 0; 0, 0, 1] ≠ 0 ∧
    l₁ < 0 ∧ 0 < l₂ ∧ 0 < l₃ := by
  sorry

end OMA.S_arxiv_2107_11106
