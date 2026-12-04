import Mathlib

/-!
# A calculation of an integral under restricted variations

Source: https://mathoverflow.net/questions/501476
Credit: @bufoproover

The question asks for the magnitude of the gradient at the origin for the Poisson
equation with right-hand side the indicator of the cylindrically symmetrized set
`S(E)`, in the setting where `S(E) = E`. We state the exact evaluation of the
Lebesgue integral to which the question reduces this calculation, without
specifying a normalization of the Poisson solution.

Let `n ≥ 2` be an integer and `V = |E|` a positive finite prescribed volume.
Write `x₁` for the first coordinate, indexed by zero in `Fin n`, and `‖x‖` for
the Euclidean norm. Let
`K = π^((n-1)/2) Γ((2n-1)/(2n-2)) / (n Γ(n²/(2n-2)))`, where `Γ` is the real
Gamma function. The set `S(E)` consists of those `x` satisfying
`‖x‖^n < x₁ K^(1/n-1) V^(1-1/n)` and
`0 ≤ x₁ ≤ K^(-1/n) V^(1/n)`.

With `Cₙ = π^(n/2) / Γ(n/2+1)` the volume of the Euclidean unit ball, the
normalized integral of `χ_{S(E)}(x) x₁ / ‖x‖^n` over all of `ℝ^n`, with
prefactor `1/(n Cₙ)`, equals `K^(1-1/n) V^(1/n) / Cₙ`. The indicator extends
the integrand by zero outside `S(E)`; in particular, the value at the origin
is zero.
-/

namespace OMA.S_mo_501476

open MeasureTheory

theorem main :
    ∀ (n : ℕ) (hn : 2 ≤ n) (V : ℝ), 0 < V →
      let d : ℝ := n
      let i : Fin n := ⟨0, lt_of_lt_of_le (by decide : (0 : ℕ) < 2) hn⟩
      let K : ℝ :=
        Real.rpow Real.pi ((d - 1) / 2) * Real.Gamma ((2 * d - 1) / (2 * d - 2)) /
          (d * Real.Gamma (d ^ 2 / (2 * d - 2)))
      let C : ℝ := Real.rpow Real.pi (d / 2) / Real.Gamma (d / 2 + 1)
      let S : Set (EuclideanSpace ℝ (Fin n)) :=
        {x | ‖x‖ ^ n < x i * Real.rpow K (1 / d - 1) * Real.rpow V (1 - 1 / d) ∧
          0 ≤ x i ∧ x i ≤ Real.rpow K (-(1 / d)) * Real.rpow V (1 / d)}
      (1 / (d * C)) *
          (∫ x : EuclideanSpace ℝ (Fin n),
            S.indicator (fun y => y i / ‖y‖ ^ n) x ∂volume) =
        Real.rpow K (1 - 1 / d) * Real.rpow V (1 / d) / C := by
  sorry

end OMA.S_mo_501476
