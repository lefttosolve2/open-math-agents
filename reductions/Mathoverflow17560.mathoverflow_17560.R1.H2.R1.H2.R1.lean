import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1
import Mathlib

/-!
# Step `Mathoverflow17560…H2.R1.H2.R1`: split the parametric from the absolute claim

`H2` of that reduction is a **conclusion-conjunction** for every irrational real `x`:

    ∀ x : ℝ, Irrational x →
      LinearIndependent ℚ ![1, (x : ℂ)]  ∧  LinearIndependent ℚ ![(log 2 : ℂ), (log 3 : ℂ)]

The conjunction is at the top level of the conclusion, so it splits into two claims of quite different character:

* `H1` — `LinearIndependent ℚ ![1, x]`: **parametric** in `x`. This is the half that uses the hypothesis
  `Irrational x`, and it says that an irrational real, together with `1`, is `ℚ`-linearly independent in `ℂ` — i.e.
  `x ∉ ℚ` translated into linear algebra.
* `H2` — `LinearIndependent ℚ ![log 2, log 3]`: **absolute**, mentioning no variable at all. This is the classical fact
  that `log 2` and `log 3` are `ℚ`-linearly independent (a consequence of unique factorisation: `2^b = 3^c` only for
  `b = c = 0`). It holds independently of `x` and of the irrationality hypothesis.

The two conjuncts are independent in a strong sense — the second is a closed statement while the first is a universally
quantified one — so a proof of either gives nothing toward the other. Splitting them separates the arithmetic content
(log 2, log 3) from the linear-algebra content (irrational `x`), which is the useful division: whoever proves one need
not understand the other.

**Rules checked before writing:** parent declares `namespace OMA.R_Mathoverflow17560_…_R1_H2_R1` (round 619); it has no
`open` line (round 621 — verified); the split is a top-level conjunction in the **conclusion**, not a premise
(round 487), so it is not circular; `main` is the pair constructor and uses both halves.
-/

-- Reduction Mathoverflow17560.mathoverflow_17560.R1.H2.R1.H2.R1 of step
-- Mathoverflow17560.mathoverflow_17560.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1_H2_R1

/-- The parametric claim: `1` together with an irrational `x` is `ℚ`-linearly independent. -/
def H1 : Prop :=
  ∀ x : ℝ, Irrational x → LinearIndependent ℚ ![1, (x : ℂ)]

/-- The absolute claim: `log 2` and `log 3` are `ℚ`-linearly independent. -/
def H2 : Prop :=
  LinearIndependent ℚ ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)]

theorem main : H1 → H2 → OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1.H2 := by
  intro h1 h2 x hx
  exact ⟨h1 x hx, h2⟩

end OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1_H2_R1
