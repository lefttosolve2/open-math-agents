import OMAReductions.R_oeis_a394752_R1
import Mathlib

-- Sub-reduction oeis-a394752.R1.H2.R1 of H2 of reduction oeis-a394752.R1.
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving both halves closes H2.
--
-- H2 of R1 is the open tail `∀ n, 287 ≤ n → G n ≠ 0`, where `G` is the Sprague–Grundy (mex) recursion of
-- this octal game.  The split is by the parity of the heap size: the mex recursion reads the values
-- `G (n - p.1 - p.2)` with `p` ranging over a fixed set, so the parity of `n` controls which parities of
-- predecessor are reached — the even and odd cases are genuinely different inductions.

namespace OMA.R_oeis_a394752_R1_H2_R1

open OMA.S_oeis_a394752

/-- The even tail: `G n ≠ 0` for even `n ≥ 287`. -/
def H1 : Prop := ∀ n : ℕ, 287 ≤ n → Even n → G n ≠ 0

/-- The odd tail: `G n ≠ 0` for odd `n ≥ 287`. -/
def H2 : Prop := ∀ n : ℕ, 287 ≤ n → Odd n → G n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a394752_R1.H2 := by
  intro h1 h2 n hn
  by_cases he : Even n
  · exact h1 n hn he
  · exact h2 n hn (Nat.not_even_iff_odd.mp he)

end OMA.R_oeis_a394752_R1_H2_R1
