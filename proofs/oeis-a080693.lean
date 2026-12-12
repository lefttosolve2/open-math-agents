import OMAStatements.S_oeis_a080693

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a080693.lean (via LTS Wiki)
-- The witness 68 comes from PR #14417. Count prime factors with multiplicity.
open ArithmeticFunction

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a080693.main) := by
  intro h
  obtain ⟨p, q, r, s, hp, hq, hr, hs, e⟩ := h 68 (by decide)
  have check : ∀ i : Fin 6, i.val.Prime → ∀ j : Fin 18, j.val.Prime →
      cardFactors (68 - i.val ^ 2 * j.val) ≠ 2 := by decide +kernel
  have a : p < 6 := by nlinarith [Nat.mul_le_mul_left (p ^ 2) hq.two_le]
  have b : q < 18 := by nlinarith [Nat.mul_le_mul_right q (Nat.pow_le_pow_left hp.two_le 2)]
  apply check ⟨p, a⟩ hp ⟨q, b⟩ hq
  rw [show 68 - p ^ 2 * q = r * s by omega, cardFactors_mul hr.ne_zero hs.ne_zero,
    cardFactors_apply_prime hr, cardFactors_apply_prime hs]
