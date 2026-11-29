import OMAStatements.S_oeis_a022462

-- Reduction oeis-a022462.R1 of A022462 (prime(n) * prime(n+2) mod prime(n+1)).
-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction of A022462 to a bound on products of consecutive prime gaps.

Write `p < p' < p''` for `prime(n), prime(n+1), prime(n+2)` and `g = p' - p`, `h = p'' - p'`.
Then `p * p'' = p' * (p + p'' - p' - 1) + (p' - g * h)`, so the claimed formula for
`p * p'' mod p'` holds exactly when `0 <= p' - g * h < p'`. The upper bound is automatic
since `g, h > 0`. Proved here: that algebra.

Remaining hypothesis `H1`: `g * h <= p'` for every `n >= 1` other than `n = 3` and `n = 8`
(the triples `5, 7, 11` and `19, 23, 29`). This is a prime-gap bound of size `sqrt p'`. -/

namespace OMA.R_oeis_a022462_R1

open OMA.S_oeis_a022462

/-- The product of two consecutive prime gaps is at most the middle prime. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≥ 1 → n ≠ 3 → n ≠ 8 →
    (nthPrime1 (n + 1) - nthPrime1 n) * (nthPrime1 (n + 2) - nthPrime1 (n + 1)) ≤
      nthPrime1 (n + 1)

lemma nthPrime1_lt (n : ℕ) (hn : n ≥ 1) : nthPrime1 n < nthPrime1 (n + 1) := by
  unfold nthPrime1
  rw [show n + 1 - 1 = (n - 1) + 1 by omega]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)

theorem main : H1 → type_of% @OMA.S_oeis_a022462.main := by
  intro h n hn h3 h8
  have hb := h n hn h3 h8
  have l1 := nthPrime1_lt n hn
  have l2 := nthPrime1_lt (n + 1) (by omega)
  set p := nthPrime1 n with hp
  set p' := nthPrime1 (n + 1) with hp'
  set p'' := nthPrime1 (n + 2) with hp''
  have hbz : ((p' : ℤ) - p) * ((p'' : ℤ) - p') ≤ p' := by
    have := hb
    zify [l1.le, l2.le] at this
    exact this
  have hpos : 0 < ((p' : ℤ) - p) * ((p'' : ℤ) - p') := by
    have b1 : (p : ℤ) < p' := by exact_mod_cast l1
    have b2 : (p' : ℤ) < p'' := by exact_mod_cast l2
    have a1 : (0 : ℤ) < (p' : ℤ) - p := by linarith
    have a2 : (0 : ℤ) < (p'' : ℤ) - p' := by linarith
    positivity
  have key : ((p * p'' : ℕ) : ℤ) =
      ((p' : ℤ) - ((p' : ℤ) - p) * ((p'' : ℤ) - p')) + (p' : ℤ) * ((p : ℤ) + p'' - p' - 1) := by
    push_cast; ring
  rw [Int.natCast_mod, key, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by linarith) (by linarith)]
  ring

end OMA.R_oeis_a022462_R1
