import OMAStatements.S_mo_423749

-- Reduction mo-423749.R1 of Is $\mathfrak q_0$ equal to the smallest cardinality of a second-countable $T_1$-space which is not a $Q$-space?
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The two questions of the MathOverflow post, separated

The pinned statement (`OMA.S_mo_423749.main`) is the conjunction of the two questions asked in
https://mathoverflow.net/questions/423749, with the three cardinals

* `q₀` — smallest cardinality of a metrizable separable space that is not a `Q`-space,
* `q₁` — the same for second-countable `T₁` spaces,
* `q₂` — the same for second-countable Hausdorff spaces.

The implications `q₁ ≤ q₀` and `q₂ ≤ q₀` hold for free (every metrizable separable space is
second-countable, and second-countable spaces are Hausdorff here only through `T₁` plus separation),
so `H1` and `H2` are each a single refinement question: whether the wider classes of spaces lower
the cardinal. They are independent: a second-countable `T₁` witness of size `q₀` says nothing about
Hausdorff witnesses, and conversely. Splitting lets the `T₁` question and the Hausdorff question be
attacked, or refuted, separately.
-/

namespace OMA.R_mo_423749_R1

open OMA.S_mo_423749

/-- Question 1: second-countable `T₁` spaces do not lower the cardinal `q₀`. -/
def H1 : Prop :=
  q1Card = q0Card

/-- Question 2: second-countable Hausdorff spaces do not lower the cardinal `q₀`. -/
def H2 : Prop :=
  q2Card = q0Card

theorem main : H1 → H2 → type_of% @OMA.S_mo_423749.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_423749_R1
