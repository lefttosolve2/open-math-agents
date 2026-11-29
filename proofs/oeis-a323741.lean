import OMAStatements.S_oeis_a323741
import Mathlib

open OMA.S_oeis_a323741 in
/-- Legendre at `k = 2n` gives a prime above `(2n)^2`; Oppermann at `x = 2n+1` gives a prime
above `(2n+1) * 2n`. The largest prime below `(2n+1)^2` is at least that prime. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a323741.main := by
  constructor
  · intro hL n hn
    obtain ⟨q, hq, h1, h2⟩ := hL (2 * n) (by omega)
    have hle : q ≤ Nat.findGreatest Nat.Prime ((2 * n + 1) ^ 2 - 1) :=
      Nat.le_findGreatest (by omega) hq
    have e1 : (2 * n + 1) ^ 2 = 4 * n ^ 2 + 4 * n + 1 := by ring
    have e2 : (2 * n) ^ 2 = 4 * n ^ 2 := by ring
    rw [a]
    omega
  · intro hO n hn
    obtain ⟨⟨q, hq, h1, h2⟩, -⟩ := hO (2 * n + 1) (by omega)
    have hle : q ≤ Nat.findGreatest Nat.Prime ((2 * n + 1) ^ 2 - 1) :=
      Nat.le_findGreatest (by omega) hq
    have e1 : (2 * n + 1) ^ 2 = 4 * n ^ 2 + 4 * n + 1 := by ring
    have e3 : (2 * n + 1) * (2 * n + 1 - 1) = 4 * n ^ 2 + 2 * n := by
      rw [Nat.add_sub_cancel]; ring
    rw [a]
    omega
