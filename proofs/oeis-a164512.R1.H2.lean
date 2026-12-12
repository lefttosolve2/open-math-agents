import OMAReductions.R_oeis_a164512_R1

theorem OMA.solution : OMA.R_oeis_a164512_R1.H2 := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  rintro q hq ⟨k, hk⟩
  let : Fact q.Prime := ⟨hq⟩
  have he := pow_orderOf_eq_one (2 : ZMod q)
  rw [hk] at he
  have hq2 : q ≠ 2 := by
    rintro rfl
    rw [pow_succ, htwo, mul_zero] at he
    exact zero_ne_one he
  apply (ZMod.exists_sq_eq_two_iff hq2).mp
  refine ⟨(2 : ZMod q) ^ (k + 1), ?_⟩
  rw [← pow_add, show k + 1 + (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, he, one_mul]
