import OMAReductions.R_oeis_a100593_R1

/-! A100593: 33 is not a sum of two semiprimes.

The finite check only: it unfolds `ways 33` into a filtered range of length 17,
rewrites each `Semiprime` into an existentially quantified pair inside a bounded range,
and decides the resulting finite goal. The asymptotic half `H1` stays open. -/

theorem OMA.solution : OMA.R_oeis_a100593_R1.H2 := OMA.R_oeis_a100593_R1.h2_true
