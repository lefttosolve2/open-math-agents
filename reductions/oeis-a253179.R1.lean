import OMAStatements.S_oeis_a253179

/-!
# Reduction oeis-a253179.R1 of A253179 (sign changes of the partial sums)

The pinned statement is the conjunction of the two directions of "the partial sums
`S m = sum_{n <= m} mu(n) * sum_{k <= n} (n/k)` change sign infinitely often": they are positive
infinitely often, and they are negative infinitely often.

The two halves are different claims and neither implies the other — a sequence that is positive
infinitely often may be eventually nonnegative, and one that is negative infinitely often may be
eventually nonpositive — so a proof of the target is exactly one proof of `H1` and one proof of
`H2`. Splitting them lets each direction be attacked on its own; in particular the numerical
sign pattern of the early partial sums (which is where a proof of either direction would have to
start) is no longer entangled with the analytic estimate for the other direction.

Note for whoever attacks these: the teammates' notes on this problem (desk notes #583317,
#946735, #1864772) argue that a proof of either half needs Landau-type oscillation input for
sums of incomplete real-character sums, and no such input is currently in Mathlib. The split is
stated here so that the two directions can be worked separately rather than together; it does
not make either direction easy.

Credit: @theopavlove
-/

namespace OMA.R_oeis_a253179_R1

/-- The positive direction: the partial sums of A253179 are positive infinitely often. -/
def H1 : Prop := ∀ N : ℕ, ∃ m > N, 0 < OMA.S_oeis_a253179.S m

/-- The negative direction: the partial sums of A253179 are negative infinitely often. -/
def H2 : Prop := ∀ N : ℕ, ∃ m > N, OMA.S_oeis_a253179.S m < 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253179.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a253179_R1
