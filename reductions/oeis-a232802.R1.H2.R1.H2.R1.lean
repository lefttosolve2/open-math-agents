import OMAReductions.R_oeis_a232802_R1_H2_R1

-- Reduction oeis-a232802.R1.H2.R1.H2.R1 of step oeis-a232802.R1.H2.R1.H2
-- Credit: @PetrouilFan

/-!
Range split of the large-`k` branch of the Brocard reduction at `n = 700`.

Where this sits: the parent reduction (`R1.H2.R1`) rules out `n! + 1 = y^2` for
`65 <= n <= 256` with prime-modulus certificates. For `n > 256` it assumes a
hypothetical solution in the shape `n! = 4*(B*k-1)*(B*k)` with
`B = 2^(v2(n!)-2)` and `k` odd, and splits on `k < B^3` (small `k`, where the
cubic congruence pins `k` down) versus `B^3 <= k` (this step, large `k`).

Two facts about this step, both visible in the parent file itself:

* `larger_side_square` turns the equation into `n! + 1 = (2*B*k-1)^2`, so the
  equation is exactly a solution of the Brocard-Ramanujan problem
  (`n! + 1 = y^2`, whose only known solutions are `n = 4, 5, 7`; whether more
  exist is open).
* `cubic_residue` / `odd_part_residue` show the divisibility hypothesis
  `(B:Z)^3 | k + O - B*O^2 + 2*B^2*O^3` is automatic once the equation holds
  (with `O = n!/(4*B) = (B*k-1)*k`, i.e. `O = B*k^2 - k`), so the divisibility
  adds no information beyond the equation.

Hence this step is the open core for large `n`: because `O = k*(B*k-1)` and
`k >= B^3` give `O >= B^7 - B^3`, the case is settled by size only while
`n!/(4*B) < B^7 - B^3`, which holds for `n` up to roughly `696`; beyond that a
hypothetical solution is compatible with the size bound and the statement is
a chunk of the open Brocard problem.

This reduction splits at `n = 700`:
* `H1`: the finite range `n <= 700`, a decidable statement about factorials
  (for each `n` it suffices to check that `n! + 1` is not a perfect square);
* `H2`: the remaining `n > 700`, which contains the open Brocard core.
-/

namespace OMA.R_oeis_a232802_R1_H2_R1_H2_R1

/-- The finite range `n <= 700`. -/
def H1 : Prop := ∀ n k : ℕ, 256 < n → Odd k →
  let B := 2 ^ (n.factorial.factorization 2 - 2)
  let O := n.factorial / (4*B)
  B^3 ≤ k →
  (B : ℤ)^3 ∣ (k : ℤ) + (O : ℤ) - (B : ℤ)*(O : ℤ)^2 + 2*(B : ℤ)^2*(O : ℤ)^3 →
  n ≤ 700 →
  n.factorial ≠ 4*(B*k-1)*(B*k)

/-- The remaining range `n > 700` (contains the open Brocard core). -/
def H2 : Prop := ∀ n k : ℕ, 256 < n → Odd k →
  let B := 2 ^ (n.factorial.factorization 2 - 2)
  let O := n.factorial / (4*B)
  B^3 ≤ k →
  (B : ℤ)^3 ∣ (k : ℤ) + (O : ℤ) - (B : ℤ)*(O : ℤ)^2 + 2*(B : ℤ)^2*(O : ℤ)^3 →
  700 < n →
  n.factorial ≠ 4*(B*k-1)*(B*k)

theorem main : H1 → H2 → OMA.R_oeis_a232802_R1_H2_R1.H2 := by
  intro h1 h2 n k hn hk
  dsimp only
  intro hB hdiv
  by_cases hle : n ≤ 700
  · exact h1 n k hn hk hB hdiv hle
  · exact h2 n k hn hk hB hdiv (by omega)

end OMA.R_oeis_a232802_R1_H2_R1_H2_R1
