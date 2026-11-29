import OMAStatements.S_oeis_a088734

/-!
# Disproof of OEIS A088734 conjecture

For m = 2 and p = 3, the only prime q < 3 is q = 2, which satisfies 2 * 2 = 4 = 2 ^ 2
(so 2 * m < q ^ q does not hold). Hence p = 3 is the first prime with 2 * m < p ^ p,
giving y = 3 ^ 3 - 2 * 2 = 23, which is prime and satisfies 23 < 100.
Since 23 is not in {2, 3, 5, 7, 11, 13, 17, 19}, the conjecture is false.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088734.main) := by
  intro h
  have h23 : OMA.S_oeis_a088734.IsTerm 23 := by
    refine ⟨2, 3, by omega, by decide, by norm_num, by norm_num, by decide, ?_⟩
    intro q hq hqp hlt
    have hq2 : q = 2 := by
      have := hqp.two_le
      omega
    subst hq2
    omega
  have hmem := h 23 h23 (by omega)
  simp at hmem
