import OMAReductions.R_oeis_a217500_R1

-- Reused by lts-wiki: OMA.R_oeis_a217500_R1.H2 states the same proposition as OMA.R_oeis_a217494_R1.H2,
-- solved in proofs/oeis-a217494.R1.H2.lean (LTS 265b211). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/265b21151df33a821001ff8d605778646a2805aa/proofs/oeis-a217494.R1.H2.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_oeis_a217500_R1.H2 := by
  intro n _ h
  unfold OMA.S_oeis_a217494.f at h
  have hs := Nat.pow_mod n 2 3
  have : n % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases r : n % 3 <;> omega
