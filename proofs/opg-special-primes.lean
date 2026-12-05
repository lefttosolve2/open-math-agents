import OMAStatements.S_opg_special_primes

-- Problem opg-special-primes: for primes p, q with q = 1 (mod p),
-- 2^((q-1)/p) = 1 (mod q) if and only if p * ord_q(2) divides q - 1.
-- Upstream: statements/opg-special-primes.lean (declaration OMA.S_opg_special_primes.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof: write q - 1 = p * m. Then (q-1)/p = m, and 2^m = 1 in Z/q exactly when the order of 2 divides m,
-- which is the same as p * ord dividing p * m = q - 1.

theorem OMA.solution : type_of% @OMA.S_opg_special_primes.main := by
  intro p q hp hq hqp
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hq.one_lt.le).mp hqp.symm
  rw [hm, Nat.mul_div_cancel_left m hp.pos, Nat.mul_dvd_mul_iff_left hp.pos, orderOf_dvd_iff_pow_eq_one,
    ← ZMod.natCast_eq_natCast_iff]
  simp
