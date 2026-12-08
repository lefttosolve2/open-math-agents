import OMAReductions.R_oeis_a181715_R1_H1_R1

/-!
Step oeis-a181715.R1.H1.R1.H2. The argument `n = 0` sends every map `m ↦ 2 ^ i * m + 1` to `1`,
and no prime divides `1`.
-/

theorem OMA.solution : OMA.R_oeis_a181715_R1_H1_R1.H2 := by
  intro s q hq
  refine ⟨0, fun i => ?_⟩
  simpa using hq.not_dvd_one
