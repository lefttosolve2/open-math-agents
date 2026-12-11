import OMAReductions.R_oeis_a273457_R1

-- Step oeis-a273457.R1.H1: hypothesis H1 of reduction oeis-a273457.R1
-- Credit: @theopavlove
-- H1 := T 15702604, i.e. n = 7851302 is a Goldbach exception: there is no prime pair
-- p < q with p + q = 15702604 and sqrt(n) < p <= sqrt(2n).
-- The two square inequalities force 2803 <= p <= 3962; on that range no p gives a prime
-- partner `15702604 - p` (140 of the 1160 values are prime). The finite check is done by
-- composing the identity of each partner, so the proof carries only the small divisors.

/-- No `p` in the forced range has a prime partner `15702604 - p`. -/
private lemma a273457_range :
    ∀ p ∈ Finset.Icc 2803 3962, p.Prime → ¬ (15702604 - p).Prime := by
  intro p hp hpp
  simp only [Finset.mem_Icc] at hp
  obtain ⟨h1, h2⟩ := hp
  interval_cases p <;> (try norm_num at hpp) <;> norm_num

theorem OMA.solution : OMA.R_oeis_a273457_R1.H1 := by
  show OMA.S_oeis_a273457.T 15702604
  refine ⟨7851302, by norm_num, by norm_num, ?_⟩
  rintro ⟨p, q, hp, hq, hpq, hsum, h1, h2⟩
  norm_num at hsum h2
  have hb1 : 2803 ≤ p := by nlinarith [h1]
  have hb2 : p ≤ 3962 := by nlinarith [h2]
  have hq_eq : q = 15702604 - p := by omega
  exact a273457_range p (by simp [hb1, hb2]) hp (hq_eq ▸ hq)
