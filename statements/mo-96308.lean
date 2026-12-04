import Mathlib

/-!
# MathOverflow 96308: smooth dependency of eigenvalues of parametrized unitary matrices

Source: https://mathoverflow.net/questions/96308
Credit: @YevhenDiachenko0

Given a family `A t` of unitary `n × n` complex matrices whose entries are smooth functions of the
real parameter `t`, the question asks whether the eigenvalues can be labelled as
`exp (i θ_1 t), ..., exp (i θ_n t)` with all `θ_i` smooth in `t`, globally or at least locally.
We state the weaker (local) form: around every `t₀` there is an open interval on which smooth
real functions `θ_i` exist such that the characteristic polynomial of `A t` is
`∏ i, (X - exp (i θ_i t))` (so the `exp (i θ_i t)` are the eigenvalues with multiplicity).
Smooth means infinitely differentiable, written as `ContDiff ℝ m` for every natural `m`.
A global labelling would in particular give a local one, so refuting this refutes both forms.
-/

namespace OMA.S_mo_96308

theorem main : ∀ (n : ℕ) (A : ℝ → Matrix (Fin n) (Fin n) ℂ),
    (∀ (m : ℕ) (i j : Fin n), ContDiff ℝ m (fun t => A t i j)) →
    (∀ t, A t ∈ Matrix.unitaryGroup (Fin n) ℂ) →
    ∀ t₀ : ℝ, ∃ ε > 0, ∃ θ : Fin n → ℝ → ℝ,
      (∀ (i : Fin n) (m : ℕ), ContDiffOn ℝ m (θ i) (Set.Ioo (t₀ - ε) (t₀ + ε))) ∧
      ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
        (A t).charpoly =
          ∏ i, (Polynomial.X - Polynomial.C (Complex.exp (Complex.I * (θ i t : ℂ)))) := by
  sorry

end OMA.S_mo_96308
