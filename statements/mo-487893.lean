import Mathlib

/-!
# The worked example m₂₁₀ = s₂₁₀ - 2 s₁₁₁ for Schur functions of weak compositions

The question asks for a combinatorial proof of `m_λ = ∑_{α ∼ λ} s_α`, where for a weak composition `α` of
length `n` the Schur function is given by the bialternant formula `s_α = a_{α+δ_n} / a_{δ_n}`, with
`δ_n = (n-1, …, 1, 0)` and `a_γ = det (x_i^{γ_{n+1-j}})`. The post works one case, quoted (TeX as posted):

'For example, if $\lambda=(2,1)$, then we have m_{210} = s_{210} + s_{120} + s_{201} + s_{102} + s_{021} +
s_{012} = s_{210} - 2 s_{111}, because $s_{120} = s_{201} = s_{012} = 0$ and $s_{102} = s_{021} = - s_{111}$.'

Reading choices.
* Three variables, `n = 3`, as in the example; the values `x : Fin 3 → ℚ` are pairwise distinct, so that
  `a_δ ≠ 0` and each quotient is the value of the polynomial it represents.
* The column index `n + 1 - j` of the post (indices from 1) is `Fin.rev j` (indices from 0).
* `m_{210}` is the monomial symmetric function of `(2,1,0)`: the sum of the six monomials `x_i² x_j`, `i ≠ j`.

Formalized here: the five relations `s_{120} = s_{201} = s_{012} = 0`, `s_{102} = s_{021} = -s_{111}`, and both
equalities of the example for `m_{210}`.

Source: https://mathoverflow.net/questions/487893
-/

namespace OMA.S_mo_487893

theorem main : ∀ x : Fin 3 → ℚ, Function.Injective x →
    let a : (Fin 3 → ℕ) → ℚ := fun γ => (Matrix.of fun i j : Fin 3 => x i ^ γ (Fin.rev j)).det
    let δ : Fin 3 → ℕ := ![2, 1, 0]
    let s : (Fin 3 → ℕ) → ℚ := fun α => a (α + δ) / a δ
    let m : ℚ := x 0 ^ 2 * x 1 + x 0 ^ 2 * x 2 + x 1 ^ 2 * x 0 + x 1 ^ 2 * x 2 +
      x 2 ^ 2 * x 0 + x 2 ^ 2 * x 1
    s ![1, 2, 0] = 0 ∧ s ![2, 0, 1] = 0 ∧ s ![0, 1, 2] = 0 ∧
    s ![1, 0, 2] = -s ![1, 1, 1] ∧ s ![0, 2, 1] = -s ![1, 1, 1] ∧
    m = s ![2, 1, 0] + s ![1, 2, 0] + s ![2, 0, 1] + s ![1, 0, 2] + s ![0, 2, 1] + s ![0, 1, 2] ∧
    m = s ![2, 1, 0] - 2 * s ![1, 1, 1] := by
  sorry

end OMA.S_mo_487893
