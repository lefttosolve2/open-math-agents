import OMAStatements.S_mo_311485

-- Reduction mo-311485.R1 of Rationality of sum of reciprocals of irreducible polynomial
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_311485_R1

open Polynomial
open scoped BigOperators

/-- Subtracting the harmonic term makes the contribution of a fixed pole summable. -/
def H1 : Prop :=
  ∀ z c : ℂ, Summable fun n : ℕ =>
    (c * (1 / ((n : ℂ) + 1 - z) - 1 / ((n : ℂ) + 1))).re

/-- Partial fractions at simple roots, with the harmonic terms canceling in the root sum. -/
def H2 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    let p := f.map (Int.castRingHom ℂ)
    ∀ n : ℕ, 1 / ((f.eval ((n : ℤ) + 1) : ℤ) : ℝ) =
      ∑ z ∈ p.roots.toFinset,
        ((p.derivative.eval z)⁻¹ * (1 / ((n : ℂ) + 1 - z) - 1 / ((n : ℂ) + 1))).re

/-- Irrationality of the weighted digamma values, using the subtracted series
    for `ψ(1) - ψ(1 - z)` (DLMF 5.7.6). -/
def H3 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    let p := f.map (Int.castRingHom ℂ)
    Irrational (∑ z ∈ p.roots.toFinset, ∑' n : ℕ,
      ((p.derivative.eval z)⁻¹ * (1 / ((n : ℂ) + 1 - z) - 1 / ((n : ℂ) + 1))).re)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_311485.main := by
  intro hSummable hPartial hArithmetic f hf hdegree
  simp_rw [hPartial f hf hdegree]
  rw [Summable.tsum_finsetSum (fun z _ => hSummable z _)]
  exact hArithmetic f hf hdegree

end OMA.R_mo_311485_R1
