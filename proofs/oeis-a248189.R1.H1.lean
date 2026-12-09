import OMAReductions.R_oeis_a248189_R1

open ArithmeticFunction

-- For each `n ≤ 15` the least admissible `m` (the sequence's own values). `σ` is evaluated by the
-- kernel; for `n = 11` and `n = 15` one large prime factor of `m² + n²` is split off first.
theorem OMA.solution : OMA.R_oeis_a248189_R1.H1 := by
  have split {a p : ℕ} (hp : p.Prime) (h : Nat.Coprime a p) : sigma 1 (a * p) = sigma 1 a * (p + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime h, sigma_one_apply p, hp.sum_divisors]
  intro n h0 h15
  interval_cases n
  · exact ⟨1, by norm_num, by decide +kernel⟩
  · exact ⟨1, by norm_num, by decide +kernel⟩
  · exact ⟨1, by norm_num, by decide +kernel⟩
  · exact ⟨7, by norm_num, by decide +kernel⟩
  · exact ⟨2, by norm_num, by decide +kernel⟩
  · exact ⟨38, by norm_num, by decide +kernel⟩
  · exact ⟨4, by norm_num, by decide +kernel⟩
  · exact ⟨81, by norm_num, by decide +kernel⟩
  · exact ⟨1, by norm_num, by decide +kernel⟩
  · exact ⟨102, by norm_num, by decide +kernel⟩
  · refine ⟨868, by norm_num, ?_⟩
    rw [show 868 ^ 2 + 11 ^ 2 = 65 * 11593 by norm_num, split (by norm_num) (by norm_num)]
    decide +kernel
  · exact ⟨1, by norm_num, by decide +kernel⟩
  · exact ⟨9, by norm_num, by decide +kernel⟩
  · exact ⟨3, by norm_num, by decide +kernel⟩
  · refine ⟨702, by norm_num, ?_⟩
    rw [show 702 ^ 2 + 15 ^ 2 = 261 * 1889 by norm_num, split (by norm_num) (by norm_num)]
    decide +kernel
