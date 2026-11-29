import Mathlib

/-!
# The exponential map onto the unitary group with eigenvalues restricted to `[0, 2π)`

Source: https://mathoverflow.net/questions/477061

Question (MathOverflow 477061). Every unitary matrix is `e^{iH}` for a Hermitian matrix `H`,
but `H` is not unique: its eigenvalues `θ_j` can be shifted by multiples of `2π`. Does restricting
every eigenvalue `θ_j` of `H` to `[0, 2π)` make the map `H ↦ e^{iH}` bijective onto the unitary
matrices?

`main` states the answer given in the comments: yes. For every `n`, the map
`H ↦ exp (i • H)` is a bijection from the `n × n` complex Hermitian matrices whose real
spectrum (set of eigenvalues) lies in `[0, 2π)` onto the unitary group `U(n)`.

Conventions:
* The matrix exponential is `NormedSpace.exp`.
* The eigenvalues of a Hermitian `H` form `spectrum ℝ H`.
-/

namespace OMA.S_mo_477061

/-- `H ↦ exp (i H)` maps the Hermitian matrices with spectrum in `[0, 2π)` bijectively onto the
unitary group. -/
theorem main :
    ∀ n : ℕ,
      Set.BijOn (fun H : Matrix (Fin n) (Fin n) ℂ => NormedSpace.exp (Complex.I • H))
        {H | H.IsHermitian ∧ spectrum ℝ H ⊆ Set.Ico 0 (2 * Real.pi)}
        (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  sorry

end OMA.S_mo_477061
