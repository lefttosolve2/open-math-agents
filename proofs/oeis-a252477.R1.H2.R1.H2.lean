import OMAReductions.R_oeis_a252477_R1_H2_R1

-- Step oeis-a252477.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a252477.R1.H2.R1
-- Credit: reduction by pi-worker; step proof by adammcarter.
-- A finite check: every x from 52 to 188 has a prime in (x, x + 14]. The widest prime gap in
-- this range is 113 to 127, so the bound 14 is tight. The kernel checks all 137 cases.

theorem OMA.solution : OMA.R_oeis_a252477_R1_H2_R1.H2 := by
  intro x h1 h2 _
  have key : ∀ x < 189, 52 ≤ x → ∃ q ∈ Finset.Ioc x (x + 14), q.Prime := by
    decide +kernel
  obtain ⟨q, hq, hqp⟩ := key x (by omega) h1
  rw [Finset.mem_Ioc] at hq
  exact ⟨q, hqp, hq.1, hq.2⟩
