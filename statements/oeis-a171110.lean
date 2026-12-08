import Mathlib

/-!
# OEIS A171110: Gromov-Witten invariants for genus 2.

Source: https://oeis.org/A171110 (OEIS Foundation, CC BY-SA 4.0).
Credit: @tijs

OEIS data (offset 1): `0, 0, 0, 27, 36855, 58444767, 122824720116`.

OEIS comment (Andrei Zabolotskii, May 03 2022):
"a(8)-a(10) are conjectured to be 346860150644700, 1301798459308709880,
6383405726993645784000 [see Belorousski & Pandharipande and Eguchi & Xeong]."

The entry gives no general formula for the sequence, so -- exactly as for the sibling
entry A171111 (Gromov-Witten invariants for genus 3, statements/oeis-a171111.lean) --
the definition below is a table of the terms, with the last three entries being the
conjectured values, and `main` states the conjecture that those are the values of
a(8), a(9), a(10).
-/

namespace OMA.S_oeis_a171110

/-- OEIS A171110: the genus-2 Gromov-Witten invariants. The first seven values are the
published terms (offset 1); the last three are the conjectured values of a(8), a(9), a(10). -/
def a171110 (n : ℕ) : ℕ :=
  [0, 0, 0, 27, 36855, 58444767, 122824720116, 346860150644700, 1301798459308709880,
    6383405726993645784000].getD (n - 1) 0

theorem main : a171110 8 = 346860150644700 ∧ a171110 9 = 1301798459308709880 ∧
    a171110 10 = 6383405726993645784000 := by
  sorry

end OMA.S_oeis_a171110
