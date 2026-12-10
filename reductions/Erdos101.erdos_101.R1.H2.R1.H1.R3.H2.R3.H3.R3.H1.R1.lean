import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R3
import Mathlib

/-!
# Step `Erdos101…H3.R3.H1.R1`: split the three conclusions about `F`

`H1` of that reduction is a **three-way conclusion-conjunction** asserted for every irreducible `F ∈ ℝ[x,y]` of
degree between `4` and `d`:

    F ≠ 0  ∧  1 ≤ F.totalDegree  ∧  4 ≤ d

The conjunction is at the top level of the conclusion, so it splits into the three facts:

* `H1` — `F ≠ 0`: non-vanishing of the polynomial. Given `Irreducible F` this is the statement that the zero
  polynomial is not irreducible, so the hypothesis must be used.
* `H2` — `1 ≤ F.totalDegree`: a degree lower bound, which combined with `4 ≤ F.totalDegree` in the hypothesis is
  genuinely derived rather than assumed (the hypothesis bounds *below* by `4`, so this follows, but only through the
  degree of a non-constant irreducible).
* `H3` — `4 ≤ d`: the **threshold** fact, independent of `F` altogether — it is a condition on the parameter `d`,
  which appears nowhere else in the conclusion.

The three are of genuinely different kinds (a non-vanishing, a degree bound on `F`, and a bound on the parameter),
and `main` uses all three. Splitting them separates the statement's content about `F` from its content about `d`,
which is the useful division: a proof about `F` need not touch `d` and vice versa.
-/

-- Reduction Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R3.H3.R3.H1.R1 of step
-- Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R3.H3.R3.H1
-- Credit: @thread3d

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R3_H1_R1

open EuclideanGeometry Finset MvPolynomial

/-- Non-vanishing of `F`. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d → F ≠ 0

/-- The degree lower bound on `F`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
    1 ≤ F.totalDegree

/-- The threshold condition on the parameter `d`. -/
def H3 : Prop :=
  ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d → 4 ≤ d

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R3.H1 := by
  intro h1 h2 h3 d F hirr h4 hle
  exact ⟨h1 d F hirr h4 hle, h2 d F hirr h4 hle, h3 d F hirr h4 hle⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R3_H1_R1
