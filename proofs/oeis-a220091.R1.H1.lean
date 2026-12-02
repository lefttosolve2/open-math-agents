import OMAReductions.R_oeis_a220091_R1

-- Step oeis-a220091.R1.H1: hypothesis H1 of reduction oeis-a220091.R1
-- Credit: @ChinesePrince07
-- H1 := ∀ n : ℕ, n ≤ 8270 → ((Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q
-- Proof: the odd branch is impossible below 18680; for each even n from 8070 to 8270 an explicit pair (p, q).

theorem OMA.solution : OMA.R_oeis_a220091_R1.H1 := by
  intro n hn h
  have h1 : Even n ∧ 8070 ≤ n := by
    rcases h with h | h
    · exact h
    · exact absurd h.2 (by omega)
  obtain ⟨hev, hlo⟩ := h1
  clear h
  interval_cases n
  · exact ⟨8053, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8069, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8069, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8069, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨7681, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨7487, 593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8059, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8081, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8081, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8081, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8087, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8089, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8089, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8093, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8093, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8093, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨7789, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8101, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8101, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8101, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8093, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8089, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8111, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8111, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8111, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8117, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8117, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8117, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8123, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8123, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8123, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨7759, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8117, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8089, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨7741, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8123, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8039, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨7237, 907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8123, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8101, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8147, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8147, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8147, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8053, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8111, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8053, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8059, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8161, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8161, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8161, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8167, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8167, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8171, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8171, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8171, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨7867, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8179, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8179, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8179, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8171, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8167, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8089, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8191, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8191, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8191, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8093, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8179, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8101, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8069, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8191, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨7927, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8209, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8209, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8209, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8171, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8117, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8219, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8221, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8221, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8221, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8123, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8209, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8231, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8233, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8233, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8237, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8237, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8237, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8243, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8243, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8243, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨7879, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8237, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8233, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨7681, 577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8243, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨7949, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8161, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8263, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8263, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact absurd hev (by decide)
  · exact ⟨8263, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
