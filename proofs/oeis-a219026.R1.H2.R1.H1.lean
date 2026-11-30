import OMAReductions.R_oeis_a219026_R1_H2_R1

-- Step oeis-a219026.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a219026.R1.H2.R1
-- Shorter proof: 25 primes p cover every even n in 151..1000; odd n are excluded by `omega`.

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a219026_R1_H2_R1.H1 := by
  intro n _ h _
  suffices ∃ p ∈ [3, 7, 11, 13, 17, 31, 37, 41, 43, 61, 71, 79, 97, 103, 107, 149, 151, 157, 173,
      197, 211, 233, 317, 331, 421], p ≤ n ∧ p.Prime ∧ (2 * n - p).Prime ∧ (2 * n + p - 2).Prime by
    obtain ⟨p, -, h⟩ := this
    exact ⟨p, h⟩
  rw [Nat.even_iff] at h
  interval_cases n <;> first | omega | norm_num
