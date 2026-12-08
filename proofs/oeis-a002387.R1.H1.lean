import OMAReductions.R_oeis_a002387_R1
import OMAReductions.R_oeis_a002387_R2

/-!
# Proof of `oeis-a002387.R1.H1`

Shortest-proof replacement. Both analytic inequalities are exactly
`harmonic_midpoint_error` from the merged reduction `oeis-a002387.R2`
(@Pixelstorm44, team note #126833): same quantifiers, same constants.
Supersedes the previous direct argument (monotone `d k = H k - log (k + 1/2)`
and `u k = d k - 1/(24 k^2)` sequences with derivative bounds); the
re-export is ~98% shorter ignoring comments and whitespace.
-/

theorem OMA.solution : OMA.R_oeis_a002387_R1.H1 := by
  exact OMA.R_oeis_a002387_R2.harmonic_midpoint_error
