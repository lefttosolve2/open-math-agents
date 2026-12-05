import OMAReductions.R_Erdos50_erdos_50_R2_H2_R2

/-!
# Small denominators are totient ratios

A rational number strictly between zero and one whose reduced denominator is at most three is
one half, one third or two thirds. These are the ratios `φ(d) / d` at `d = 2`, `d = 6` and
`d = 3`.
-/

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H2_R2.H1 := by
  intro q h0 h1 hden
  have hq0 : (0 : ℚ) < q := by exact_mod_cast h0
  have hq1 : q < 1 := by exact_mod_cast h1
  have hdpos : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hqe : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hnum0 : 0 < q.num := Rat.num_pos.mpr hq0
  have hnumlt : q.num < (q.den : ℤ) := by
    have h : (q.num : ℚ) / (q.den : ℚ) < 1 := by rw [← hqe]; exact hq1
    rw [div_lt_one hdpos] at h
    exact_mod_cast h
  have key : q = 1 / 2 ∨ q = 1 / 3 ∨ q = 2 / 3 := by
    obtain ⟨d, hd⟩ : ∃ d, q.den = d := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n, q.num = n := ⟨_, rfl⟩
    have hd1 : 1 ≤ d := hd ▸ q.den_pos
    rw [hd] at hden hnumlt hqe
    rw [hn] at hnum0 hnumlt hqe
    interval_cases d <;> interval_cases n <;> norm_num [hqe]
  rcases key with h | h | h
  · refine ⟨2, by norm_num, ?_⟩
    rw [h, Nat.totient_two]
    norm_num
  · refine ⟨6, by norm_num, ?_⟩
    have h6 : Nat.totient 6 = 2 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num,
        Nat.totient_mul (by norm_num), Nat.totient_two, Nat.totient_prime Nat.prime_three]
    rw [h, h6]
    norm_num
  · refine ⟨3, by norm_num, ?_⟩
    rw [h, Nat.totient_prime Nat.prime_three]
    norm_num
