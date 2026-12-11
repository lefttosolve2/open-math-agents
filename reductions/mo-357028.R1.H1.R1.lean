import OMAReductions.R_mo_357028_R1
import Mathlib

/-!
# Step `mo-357028.R1.H1`: the inequality and its sharpness

`H1` of that reduction is the sharp statement

    IsLeast {C : ℝ | ∀ u, Admissible u → sqNorm u ≤ C * energy u} (1 / (2π²)),

which unfolds to a **conjunction in the conclusion**: the constant belongs to the admissible set, and it is a
lower bound for it. Those are two mathematically different obligations, exactly as R1's own header says
("the inequality holds for it, and no smaller constant works"):

* `H1` — **validity**: for every admissible `u`, `sqNorm u ≤ (1/(2π²)) * energy u`. This is the analytic
  inequality, and it alone says nothing about optimality.
* `H2` — **sharpness**: every `C` satisfying the inequality satisfies `1/(2π²) ≤ C`, i.e. no smaller constant
  works. This is a lower bound on the whole constant set, usually obtained from the extremiser, and it alone
  says nothing about whether the inequality is true.

Neither implies the other: a valid but non-sharp constant satisfies `H1` and fails `H2`, and a sharp but
invalid one fails `H1`. `main` is the pair constructor for `IsLeast`.
-/

-- Reduction mo-357028.R1.H1.R1 of step mo-357028.R1.H1
-- Credit: @thread3d

namespace OMA.R_mo_357028_R1_H1_R1

open MeasureTheory OMA.S_mo_357028

/-- Validity of the inequality at the constant `1/(2π²)`. -/
def H1 : Prop :=
  ∀ u : ℝ × ℝ → ℝ, Admissible u → sqNorm u ≤ 1 / (2 * Real.pi ^ 2) * energy u

/-- Sharpness: no smaller constant works. -/
def H2 : Prop :=
  ∀ C : ℝ, (∀ u : ℝ × ℝ → ℝ, Admissible u → sqNorm u ≤ C * energy u) →
    1 / (2 * Real.pi ^ 2) ≤ C

theorem main : H1 → H2 → OMA.R_mo_357028_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_357028_R1_H1_R1
