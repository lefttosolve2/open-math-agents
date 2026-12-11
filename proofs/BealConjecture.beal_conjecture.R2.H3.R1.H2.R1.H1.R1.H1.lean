import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1
-- BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H1
-- Credit: @moopmopper

/-!
Disproof by counterexample. `x = 1`, `y = -1`, `z = 0` is a primitive solution of
`x ^ 3 + y ^ 3 = z ^ 5`: `1` and `-1` are units, so all three pairs are coprime. But
`z.natAbs = 0`, not `1`. The classification of primitive solutions concerns `x * y * z ≠ 0`;
this hypothesis omits that condition, so as stated it is false and this branch of the
reduction cannot close.
-/

theorem OMA.disproof : ¬ OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro h
  have h1 := h 1 (-1) 0 isCoprime_one_left isCoprime_one_left isCoprime_one_left.neg_left
    (by norm_num)
  norm_num at h1
