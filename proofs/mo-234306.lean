import OMAStatements.S_mo_234306

/-!
# Disproof of the `E × E`, `a = 1` supersingularity claim (MO 234306)

For any elliptic curve `E : y² = x³ + A x + B` over `ℚ` with good reduction at a prime `p`,
the reciprocal Frobenius polynomial of `E × E` modulo `p` is `(1 - trace * X)²`, which has
degree at most `2` (in fact `0` or `2`). Hence `4 - deg((1 - trace * X)²) ≥ 2 ≠ 1` at every
prime `p` (reflecting that `E × E` has even `p`-rank `0` or `2`, never `1`). Taking the
non-degenerate elliptic curve `A = 1, B = 1` (`4 A³ + 27 B² = 31 ≠ 0`) therefore gives an
empty set of primes satisfying the condition, refuting `OMA.S_mo_234306.main`.
-/

open OMA.S_mo_234306

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234306.main) := by
  intro hmain
  have hinf := hmain 1 1 (by decide)
  obtain ⟨p, hp, hdeg⟩ := hinf.nonempty
  have : NeZero p := ⟨hp.1.ne_zero⟩
  have hlin : ((1 : Polynomial (ZMod p)) -
      Polynomial.C (trace 1 1 p : ZMod p) * Polynomial.X).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hC := Polynomial.natDegree_C (trace 1 1 p : ZMod p)
    have hX := Polynomial.natDegree_X_le (R := ZMod p)
    omega
  have hsq : (((1 : Polynomial (ZMod p)) -
      Polynomial.C (trace 1 1 p : ZMod p) * Polynomial.X) ^ 2).natDegree ≤ 2 := by
    rw [sq]
    refine le_trans Polynomial.natDegree_mul_le ?_
    omega
  omega
