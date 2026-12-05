import OMAReductions.R_Kourovka_20_51_kourovka_20_51_R2_H1_R2

-- Step Kourovka.20.51.kourovka_20_51.R2.H1.R2.H1: hypothesis H1 of reduction Kourovka.20.51.kourovka_20_51.R2.H1.R2
-- Credit: @sdphadke
-- Finite check over primes t in (3, 1000]: for each prime t the witness d below
-- (found by computer search) makes every prime factor of d*(t-d)+1 congruent to 1 mod d.
-- Composite t are closed by exhibiting a proper divisor (decide on Nat.Prime hits
-- maxRecDepth for larger n, so no `by decide` on primality is used anywhere).

theorem OMA.solution : OMA.R_Kourovka_20_51_kourovka_20_51_R2_H1_R2.H1 := by
  intro t ht h3 ht1000
  interval_cases t
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (5 - 3) + 1 = 7 := by norm_num
    rw [e] at h
    have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (7 - 3) + 1 = 13 := by norm_num
    rw [e] at h
    have hpq : p = 13 := ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (11 - 5) + 1 = 31 := by norm_num
    rw [e] at h
    have hpq : p = 31 := ((Nat.dvd_prime (by norm_num : Nat.Prime 31)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (13 - 3) + 1 = 31 := by norm_num
    rw [e] at h
    have hpq : p = 31 := ((Nat.dvd_prime (by norm_num : Nat.Prime 31)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (17 - 3) + 1 = 43 := by norm_num
    rw [e] at h
    have hpq : p = 43 := ((Nat.dvd_prime (by norm_num : Nat.Prime 43)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (19 - 3) + 1 = 7 * (7) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (23 - 3) + 1 = 61 := by norm_num
    rw [e] at h
    have hpq : p = 61 := ((Nat.dvd_prime (by norm_num : Nat.Prime 61)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (29 - 3) + 1 = 79 := by norm_num
    rw [e] at h
    have hpq : p = 79 := ((Nat.dvd_prime (by norm_num : Nat.Prime 79)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (31 - 5) + 1 = 131 := by norm_num
    rw [e] at h
    have hpq : p = 131 := ((Nat.dvd_prime (by norm_num : Nat.Prime 131)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (37 - 3) + 1 = 103 := by norm_num
    rw [e] at h
    have hpq : p = 103 := ((Nat.dvd_prime (by norm_num : Nat.Prime 103)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (41 - 5) + 1 = 181 := by norm_num
    rw [e] at h
    have hpq : p = 181 := ((Nat.dvd_prime (by norm_num : Nat.Prime 181)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (43 - 5) + 1 = 191 := by norm_num
    rw [e] at h
    have hpq : p = 191 := ((Nat.dvd_prime (by norm_num : Nat.Prime 191)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (47 - 3) + 1 = 7 * (19) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 19 := ((Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (53 - 3) + 1 = 151 := by norm_num
    rw [e] at h
    have hpq : p = 151 := ((Nat.dvd_prime (by norm_num : Nat.Prime 151)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (59 - 3) + 1 = 13 * (13) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 13 := ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 13 := ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (61 - 5) + 1 = 281 := by norm_num
    rw [e] at h
    have hpq : p = 281 := ((Nat.dvd_prime (by norm_num : Nat.Prime 281)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (67 - 3) + 1 = 193 := by norm_num
    rw [e] at h
    have hpq : p = 193 := ((Nat.dvd_prime (by norm_num : Nat.Prime 193)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (71 - 5) + 1 = 331 := by norm_num
    rw [e] at h
    have hpq : p = 331 := ((Nat.dvd_prime (by norm_num : Nat.Prime 331)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (73 - 3) + 1 = 211 := by norm_num
    rw [e] at h
    have hpq : p = 211 := ((Nat.dvd_prime (by norm_num : Nat.Prime 211)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (79 - 3) + 1 = 229 := by norm_num
    rw [e] at h
    have hpq : p = 229 := ((Nat.dvd_prime (by norm_num : Nat.Prime 229)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (83 - 3) + 1 = 241 := by norm_num
    rw [e] at h
    have hpq : p = 241 := ((Nat.dvd_prime (by norm_num : Nat.Prime 241)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (89 - 3) + 1 = 7 * (37) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 37 := ((Nat.dvd_prime (by norm_num : Nat.Prime 37)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (97 - 3) + 1 = 283 := by norm_num
    rw [e] at h
    have hpq : p = 283 := ((Nat.dvd_prime (by norm_num : Nat.Prime 283)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨7, by norm_num, by norm_num, ⟨3, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 7 * (101 - 7) + 1 = 659 := by norm_num
    rw [e] at h
    have hpq : p = 659 := ((Nat.dvd_prime (by norm_num : Nat.Prime 659)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (103 - 3) + 1 = 7 * (43) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 43 := ((Nat.dvd_prime (by norm_num : Nat.Prime 43)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (107 - 3) + 1 = 313 := by norm_num
    rw [e] at h
    have hpq : p = 313 := ((Nat.dvd_prime (by norm_num : Nat.Prime 313)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (109 - 5) + 1 = 521 := by norm_num
    rw [e] at h
    have hpq : p = 521 := ((Nat.dvd_prime (by norm_num : Nat.Prime 521)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (113 - 3) + 1 = 331 := by norm_num
    rw [e] at h
    have hpq : p = 331 := ((Nat.dvd_prime (by norm_num : Nat.Prime 331)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (127 - 3) + 1 = 373 := by norm_num
    rw [e] at h
    have hpq : p = 373 := ((Nat.dvd_prime (by norm_num : Nat.Prime 373)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (131 - 5) + 1 = 631 := by norm_num
    rw [e] at h
    have hpq : p = 631 := ((Nat.dvd_prime (by norm_num : Nat.Prime 631)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (137 - 3) + 1 = 13 * (31) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 13 := ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 31 := ((Nat.dvd_prime (by norm_num : Nat.Prime 31)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (139 - 3) + 1 = 409 := by norm_num
    rw [e] at h
    have hpq : p = 409 := ((Nat.dvd_prime (by norm_num : Nat.Prime 409)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (149 - 3) + 1 = 439 := by norm_num
    rw [e] at h
    have hpq : p = 439 := ((Nat.dvd_prime (by norm_num : Nat.Prime 439)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨7, by norm_num, by norm_num, ⟨3, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 7 * (151 - 7) + 1 = 1009 := by norm_num
    rw [e] at h
    have hpq : p = 1009 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1009)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (157 - 3) + 1 = 463 := by norm_num
    rw [e] at h
    have hpq : p = 463 := ((Nat.dvd_prime (by norm_num : Nat.Prime 463)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (163 - 3) + 1 = 13 * (37) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 13 := ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 37 := ((Nat.dvd_prime (by norm_num : Nat.Prime 37)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (167 - 5) + 1 = 811 := by norm_num
    rw [e] at h
    have hpq : p = 811 := ((Nat.dvd_prime (by norm_num : Nat.Prime 811)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 13 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (173 - 3) + 1 = 7 * (73) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 73 := ((Nat.dvd_prime (by norm_num : Nat.Prime 73)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨9, by norm_num, by norm_num, ⟨4, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 9 * (179 - 9) + 1 = 1531 := by norm_num
    rw [e] at h
    have hpq : p = 1531 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1531)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (181 - 5) + 1 = 881 := by norm_num
    rw [e] at h
    have hpq : p = 881 := ((Nat.dvd_prime (by norm_num : Nat.Prime 881)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨7, by norm_num, by norm_num, ⟨3, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 7 * (191 - 7) + 1 = 1289 := by norm_num
    rw [e] at h
    have hpq : p = 1289 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1289)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (193 - 3) + 1 = 571 := by norm_num
    rw [e] at h
    have hpq : p = 571 := ((Nat.dvd_prime (by norm_num : Nat.Prime 571)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (197 - 5) + 1 = 31 * (31) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 31 := ((Nat.dvd_prime (by norm_num : Nat.Prime 31)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 31 := ((Nat.dvd_prime (by norm_num : Nat.Prime 31)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (199 - 3) + 1 = 19 * (31) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 19 := ((Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 31 := ((Nat.dvd_prime (by norm_num : Nat.Prime 31)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (211 - 5) + 1 = 1031 := by norm_num
    rw [e] at h
    have hpq : p = 1031 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1031)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 13 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (223 - 3) + 1 = 661 := by norm_num
    rw [e] at h
    have hpq : p = 661 := ((Nat.dvd_prime (by norm_num : Nat.Prime 661)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (227 - 3) + 1 = 673 := by norm_num
    rw [e] at h
    have hpq : p = 673 := ((Nat.dvd_prime (by norm_num : Nat.Prime 673)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (229 - 3) + 1 = 7 * (97) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 97 := ((Nat.dvd_prime (by norm_num : Nat.Prime 97)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (233 - 3) + 1 = 691 := by norm_num
    rw [e] at h
    have hpq : p = 691 := ((Nat.dvd_prime (by norm_num : Nat.Prime 691)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (239 - 3) + 1 = 709 := by norm_num
    rw [e] at h
    have hpq : p = 709 := ((Nat.dvd_prime (by norm_num : Nat.Prime 709)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (241 - 5) + 1 = 1181 := by norm_num
    rw [e] at h
    have hpq : p = 1181 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1181)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 13 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (251 - 5) + 1 = 1231 := by norm_num
    rw [e] at h
    have hpq : p = 1231 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1231)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (257 - 3) + 1 = 7 * (109) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 109 := ((Nat.dvd_prime (by norm_num : Nat.Prime 109)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (263 - 5) + 1 = 1291 := by norm_num
    rw [e] at h
    have hpq : p = 1291 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1291)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (269 - 5) + 1 = 1321 := by norm_num
    rw [e] at h
    have hpq : p = 1321 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1321)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (271 - 5) + 1 = 11 * (11 * (11)) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 11 := ((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      rcases (hp.dvd_mul).mp h2 with h1 | h2
      ·
        have hpq : p = 11 := ((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h1).resolve_left hp.ne_one
        subst hpq
        decide
      ·
        have hpq : p = 11 := ((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h2).resolve_left hp.ne_one
        subst hpq
        decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (277 - 3) + 1 = 823 := by norm_num
    rw [e] at h
    have hpq : p = 823 := ((Nat.dvd_prime (by norm_num : Nat.Prime 823)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (281 - 5) + 1 = 1381 := by norm_num
    rw [e] at h
    have hpq : p = 1381 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1381)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨7, by norm_num, by norm_num, ⟨3, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 7 * (283 - 7) + 1 = 1933 := by norm_num
    rw [e] at h
    have hpq : p = 1933 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1933)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 17 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (293 - 3) + 1 = 13 * (67) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 13 := ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 67 := ((Nat.dvd_prime (by norm_num : Nat.Prime 67)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 13 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (307 - 5) + 1 = 1511 := by norm_num
    rw [e] at h
    have hpq : p = 1511 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1511)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (311 - 5) + 1 = 1531 := by norm_num
    rw [e] at h
    have hpq : p = 1531 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1531)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (313 - 3) + 1 = 7 * (7 * (19)) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      rcases (hp.dvd_mul).mp h2 with h1 | h2
      ·
        have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
        subst hpq
        decide
      ·
        have hpq : p = 19 := ((Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp h2).resolve_left hp.ne_one
        subst hpq
        decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨17, by norm_num, by norm_num, ⟨8, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 17 * (317 - 17) + 1 = 5101 := by norm_num
    rw [e] at h
    have hpq : p = 5101 := ((Nat.dvd_prime (by norm_num : Nat.Prime 5101)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 17 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨7, by norm_num, by norm_num, ⟨3, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 7 * (331 - 7) + 1 = 2269 := by norm_num
    rw [e] at h
    have hpq : p = 2269 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2269)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (337 - 5) + 1 = 11 * (151) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 11 := ((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 151 := ((Nat.dvd_prime (by norm_num : Nat.Prime 151)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (347 - 3) + 1 = 1033 := by norm_num
    rw [e] at h
    have hpq : p = 1033 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1033)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (349 - 3) + 1 = 1039 := by norm_num
    rw [e] at h
    have hpq : p = 1039 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1039)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (353 - 3) + 1 = 1051 := by norm_num
    rw [e] at h
    have hpq : p = 1051 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1051)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (359 - 3) + 1 = 1069 := by norm_num
    rw [e] at h
    have hpq : p = 1069 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1069)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 19 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (367 - 3) + 1 = 1093 := by norm_num
    rw [e] at h
    have hpq : p = 1093 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1093)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨17, by norm_num, by norm_num, ⟨8, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 17 * (373 - 17) + 1 = 6053 := by norm_num
    rw [e] at h
    have hpq : p = 6053 := ((Nat.dvd_prime (by norm_num : Nat.Prime 6053)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 13 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (379 - 3) + 1 = 1129 := by norm_num
    rw [e] at h
    have hpq : p = 1129 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1129)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (383 - 3) + 1 = 7 * (163) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 163 := ((Nat.dvd_prime (by norm_num : Nat.Prime 163)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (389 - 3) + 1 = 19 * (61) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 19 := ((Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 61 := ((Nat.dvd_prime (by norm_num : Nat.Prime 61)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 17 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (397 - 3) + 1 = 7 * (13 * (13)) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      rcases (hp.dvd_mul).mp h2 with h1 | h2
      ·
        have hpq : p = 13 := ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h1).resolve_left hp.ne_one
        subst hpq
        decide
      ·
        have hpq : p = 13 := ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h2).resolve_left hp.ne_one
        subst hpq
        decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨9, by norm_num, by norm_num, ⟨4, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 9 * (401 - 9) + 1 = 3529 := by norm_num
    rw [e] at h
    have hpq : p = 3529 := ((Nat.dvd_prime (by norm_num : Nat.Prime 3529)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 13 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨19, by norm_num, by norm_num, ⟨9, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 19 * (409 - 19) + 1 = 7411 := by norm_num
    rw [e] at h
    have hpq : p = 7411 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7411)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (419 - 3) + 1 = 1249 := by norm_num
    rw [e] at h
    have hpq : p = 1249 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1249)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (421 - 5) + 1 = 2081 := by norm_num
    rw [e] at h
    have hpq : p = 2081 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2081)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (431 - 5) + 1 = 2131 := by norm_num
    rw [e] at h
    have hpq : p = 2131 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2131)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (433 - 3) + 1 = 1291 := by norm_num
    rw [e] at h
    have hpq : p = 1291 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1291)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 19 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨15, by norm_num, by norm_num, ⟨7, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 15 * (439 - 15) + 1 = 6361 := by norm_num
    rw [e] at h
    have hpq : p = 6361 := ((Nat.dvd_prime (by norm_num : Nat.Prime 6361)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (443 - 3) + 1 = 1321 := by norm_num
    rw [e] at h
    have hpq : p = 1321 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1321)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (449 - 3) + 1 = 13 * (103) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 13 := ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 103 := ((Nat.dvd_prime (by norm_num : Nat.Prime 103)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨9, by norm_num, by norm_num, ⟨4, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 9 * (457 - 9) + 1 = 37 * (109) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 37 := ((Nat.dvd_prime (by norm_num : Nat.Prime 37)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 109 := ((Nat.dvd_prime (by norm_num : Nat.Prime 109)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (461 - 5) + 1 = 2281 := by norm_num
    rw [e] at h
    have hpq : p = 2281 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2281)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (463 - 3) + 1 = 1381 := by norm_num
    rw [e] at h
    have hpq : p = 1381 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1381)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (467 - 3) + 1 = 7 * (199) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 199 := ((Nat.dvd_prime (by norm_num : Nat.Prime 199)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (479 - 3) + 1 = 1429 := by norm_num
    rw [e] at h
    have hpq : p = 1429 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1429)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 13 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (487 - 3) + 1 = 1453 := by norm_num
    rw [e] at h
    have hpq : p = 1453 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1453)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨7, by norm_num, by norm_num, ⟨3, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 7 * (491 - 7) + 1 = 3389 := by norm_num
    rw [e] at h
    have hpq : p = 3389 := ((Nat.dvd_prime (by norm_num : Nat.Prime 3389)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 17 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (499 - 3) + 1 = 1489 := by norm_num
    rw [e] at h
    have hpq : p = 1489 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1489)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (503 - 3) + 1 = 19 * (79) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 19 := ((Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 79 := ((Nat.dvd_prime (by norm_num : Nat.Prime 79)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (509 - 3) + 1 = 7 * (7 * (31)) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      rcases (hp.dvd_mul).mp h2 with h1 | h2
      ·
        have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
        subst hpq
        decide
      ·
        have hpq : p = 31 := ((Nat.dvd_prime (by norm_num : Nat.Prime 31)).mp h2).resolve_left hp.ne_one
        subst hpq
        decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨15, by norm_num, by norm_num, ⟨7, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 15 * (521 - 15) + 1 = 7591 := by norm_num
    rw [e] at h
    have hpq : p = 7591 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7591)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (523 - 3) + 1 = 7 * (223) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 223 := ((Nat.dvd_prime (by norm_num : Nat.Prime 223)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 17 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 23 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 13 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨7, by norm_num, by norm_num, ⟨3, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 7 * (541 - 7) + 1 = 3739 := by norm_num
    rw [e] at h
    have hpq : p = 3739 := ((Nat.dvd_prime (by norm_num : Nat.Prime 3739)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (547 - 5) + 1 = 2711 := by norm_num
    rw [e] at h
    have hpq : p = 2711 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2711)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 19 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (557 - 3) + 1 = 1663 := by norm_num
    rw [e] at h
    have hpq : p = 1663 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1663)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 13 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (563 - 5) + 1 = 2791 := by norm_num
    rw [e] at h
    have hpq : p = 2791 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2791)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (569 - 3) + 1 = 1699 := by norm_num
    rw [e] at h
    have hpq : p = 1699 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1699)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨9, by norm_num, by norm_num, ⟨4, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 9 * (571 - 9) + 1 = 5059 := by norm_num
    rw [e] at h
    have hpq : p = 5059 := ((Nat.dvd_prime (by norm_num : Nat.Prime 5059)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (577 - 3) + 1 = 1723 := by norm_num
    rw [e] at h
    have hpq : p = 1723 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1723)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (587 - 3) + 1 = 1753 := by norm_num
    rw [e] at h
    have hpq : p = 1753 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1753)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 19 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨13, by norm_num, by norm_num, ⟨6, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 13 * (593 - 13) + 1 = 7541 := by norm_num
    rw [e] at h
    have hpq : p = 7541 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7541)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (599 - 3) + 1 = 1789 := by norm_num
    rw [e] at h
    have hpq : p = 1789 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1789)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (601 - 5) + 1 = 11 * (271) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 11 := ((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 271 := ((Nat.dvd_prime (by norm_num : Nat.Prime 271)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (607 - 3) + 1 = 7 * (7 * (37)) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      rcases (hp.dvd_mul).mp h2 with h1 | h2
      ·
        have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
        subst hpq
        decide
      ·
        have hpq : p = 37 := ((Nat.dvd_prime (by norm_num : Nat.Prime 37)).mp h2).resolve_left hp.ne_one
        subst hpq
        decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 13 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (613 - 3) + 1 = 1831 := by norm_num
    rw [e] at h
    have hpq : p = 1831 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1831)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (617 - 3) + 1 = 19 * (97) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 19 := ((Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 97 := ((Nat.dvd_prime (by norm_num : Nat.Prime 97)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (619 - 3) + 1 = 43 * (43) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 43 := ((Nat.dvd_prime (by norm_num : Nat.Prime 43)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 43 := ((Nat.dvd_prime (by norm_num : Nat.Prime 43)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 17 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (631 - 5) + 1 = 31 * (101) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 31 := ((Nat.dvd_prime (by norm_num : Nat.Prime 31)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 101 := ((Nat.dvd_prime (by norm_num : Nat.Prime 101)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (641 - 5) + 1 = 3181 := by norm_num
    rw [e] at h
    have hpq : p = 3181 := ((Nat.dvd_prime (by norm_num : Nat.Prime 3181)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (643 - 5) + 1 = 3191 := by norm_num
    rw [e] at h
    have hpq : p = 3191 := ((Nat.dvd_prime (by norm_num : Nat.Prime 3191)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (647 - 3) + 1 = 1933 := by norm_num
    rw [e] at h
    have hpq : p = 1933 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1933)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (653 - 3) + 1 = 1951 := by norm_num
    rw [e] at h
    have hpq : p = 1951 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1951)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (659 - 5) + 1 = 3271 := by norm_num
    rw [e] at h
    have hpq : p = 3271 := ((Nat.dvd_prime (by norm_num : Nat.Prime 3271)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨9, by norm_num, by norm_num, ⟨4, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 9 * (661 - 9) + 1 = 5869 := by norm_num
    rw [e] at h
    have hpq : p = 5869 := ((Nat.dvd_prime (by norm_num : Nat.Prime 5869)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 23 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (673 - 3) + 1 = 2011 := by norm_num
    rw [e] at h
    have hpq : p = 2011 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2011)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (677 - 5) + 1 = 3361 := by norm_num
    rw [e] at h
    have hpq : p = 3361 := ((Nat.dvd_prime (by norm_num : Nat.Prime 3361)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (683 - 3) + 1 = 13 * (157) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 13 := ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 157 := ((Nat.dvd_prime (by norm_num : Nat.Prime 157)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 13 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨7, by norm_num, by norm_num, ⟨3, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 7 * (691 - 7) + 1 = 4789 := by norm_num
    rw [e] at h
    have hpq : p = 4789 := ((Nat.dvd_prime (by norm_num : Nat.Prime 4789)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 17 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨7, by norm_num, by norm_num, ⟨3, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 7 * (701 - 7) + 1 = 43 * (113) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 43 := ((Nat.dvd_prime (by norm_num : Nat.Prime 43)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 113 := ((Nat.dvd_prime (by norm_num : Nat.Prime 113)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 19 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (709 - 3) + 1 = 13 * (163) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 13 := ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 163 := ((Nat.dvd_prime (by norm_num : Nat.Prime 163)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 23 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (719 - 3) + 1 = 7 * (307) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 307 := ((Nat.dvd_prime (by norm_num : Nat.Prime 307)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨7, by norm_num, by norm_num, ⟨3, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 7 * (727 - 7) + 1 = 71 * (71) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 71 := ((Nat.dvd_prime (by norm_num : Nat.Prime 71)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 71 := ((Nat.dvd_prime (by norm_num : Nat.Prime 71)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 17 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (733 - 3) + 1 = 7 * (313) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 313 := ((Nat.dvd_prime (by norm_num : Nat.Prime 313)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (739 - 5) + 1 = 3671 := by norm_num
    rw [e] at h
    have hpq : p = 3671 := ((Nat.dvd_prime (by norm_num : Nat.Prime 3671)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (743 - 3) + 1 = 2221 := by norm_num
    rw [e] at h
    have hpq : p = 2221 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2221)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨7, by norm_num, by norm_num, ⟨3, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 7 * (751 - 7) + 1 = 5209 := by norm_num
    rw [e] at h
    have hpq : p = 5209 := ((Nat.dvd_prime (by norm_num : Nat.Prime 5209)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (757 - 3) + 1 = 31 * (73) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 31 := ((Nat.dvd_prime (by norm_num : Nat.Prime 31)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 73 := ((Nat.dvd_prime (by norm_num : Nat.Prime 73)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨7, by norm_num, by norm_num, ⟨3, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 7 * (761 - 7) + 1 = 5279 := by norm_num
    rw [e] at h
    have hpq : p = 5279 := ((Nat.dvd_prime (by norm_num : Nat.Prime 5279)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 13 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (769 - 5) + 1 = 3821 := by norm_num
    rw [e] at h
    have hpq : p = 3821 := ((Nat.dvd_prime (by norm_num : Nat.Prime 3821)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (773 - 3) + 1 = 2311 := by norm_num
    rw [e] at h
    have hpq : p = 2311 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2311)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 19 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (787 - 3) + 1 = 13 * (181) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 13 := ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 181 := ((Nat.dvd_prime (by norm_num : Nat.Prime 181)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 13 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (797 - 3) + 1 = 2383 := by norm_num
    rw [e] at h
    have hpq : p = 2383 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2383)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 17 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (809 - 5) + 1 = 4021 := by norm_num
    rw [e] at h
    have hpq : p = 4021 := ((Nat.dvd_prime (by norm_num : Nat.Prime 4021)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨9, by norm_num, by norm_num, ⟨4, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 9 * (811 - 9) + 1 = 7219 := by norm_num
    rw [e] at h
    have hpq : p = 7219 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7219)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 19 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨9, by norm_num, by norm_num, ⟨4, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 9 * (821 - 9) + 1 = 7309 := by norm_num
    rw [e] at h
    have hpq : p = 7309 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7309)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (823 - 5) + 1 = 4091 := by norm_num
    rw [e] at h
    have hpq : p = 4091 := ((Nat.dvd_prime (by norm_num : Nat.Prime 4091)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (827 - 3) + 1 = 2473 := by norm_num
    rw [e] at h
    have hpq : p = 2473 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2473)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (829 - 3) + 1 = 37 * (67) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 37 := ((Nat.dvd_prime (by norm_num : Nat.Prime 37)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 67 := ((Nat.dvd_prime (by norm_num : Nat.Prime 67)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (839 - 3) + 1 = 13 * (193) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 13 := ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 193 := ((Nat.dvd_prime (by norm_num : Nat.Prime 193)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 29 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 23 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (853 - 3) + 1 = 2551 := by norm_num
    rw [e] at h
    have hpq : p = 2551 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2551)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (857 - 5) + 1 = 4261 := by norm_num
    rw [e] at h
    have hpq : p = 4261 := ((Nat.dvd_prime (by norm_num : Nat.Prime 4261)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (859 - 3) + 1 = 7 * (367) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 367 := ((Nat.dvd_prime (by norm_num : Nat.Prime 367)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨9, by norm_num, by norm_num, ⟨4, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 9 * (863 - 9) + 1 = 7687 := by norm_num
    rw [e] at h
    have hpq : p = 7687 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7687)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 13 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (877 - 3) + 1 = 43 * (61) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 43 := ((Nat.dvd_prime (by norm_num : Nat.Prime 43)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 61 := ((Nat.dvd_prime (by norm_num : Nat.Prime 61)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨7, by norm_num, by norm_num, ⟨3, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 7 * (881 - 7) + 1 = 29 * (211) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 29 := ((Nat.dvd_prime (by norm_num : Nat.Prime 29)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 211 := ((Nat.dvd_prime (by norm_num : Nat.Prime 211)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (883 - 3) + 1 = 19 * (139) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 19 := ((Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 139 := ((Nat.dvd_prime (by norm_num : Nat.Prime 139)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (887 - 3) + 1 = 7 * (379) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 379 := ((Nat.dvd_prime (by norm_num : Nat.Prime 379)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 19 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 29 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 17 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (907 - 3) + 1 = 2713 := by norm_num
    rw [e] at h
    have hpq : p = 2713 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2713)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨7, by norm_num, by norm_num, ⟨3, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 7 * (911 - 7) + 1 = 6329 := by norm_num
    rw [e] at h
    have hpq : p = 6329 := ((Nat.dvd_prime (by norm_num : Nat.Prime 6329)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (919 - 3) + 1 = 2749 := by norm_num
    rw [e] at h
    have hpq : p = 2749 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2749)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 13 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (929 - 3) + 1 = 7 * (397) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 397 := ((Nat.dvd_prime (by norm_num : Nat.Prime 397)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (937 - 3) + 1 = 2803 := by norm_num
    rw [e] at h
    have hpq : p = 2803 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2803)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (941 - 5) + 1 = 31 * (151) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 31 := ((Nat.dvd_prime (by norm_num : Nat.Prime 31)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 151 := ((Nat.dvd_prime (by norm_num : Nat.Prime 151)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 23 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (947 - 3) + 1 = 2833 := by norm_num
    rw [e] at h
    have hpq : p = 2833 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2833)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 13 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (953 - 3) + 1 = 2851 := by norm_num
    rw [e] at h
    have hpq : p = 2851 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2851)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 31 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨9, by norm_num, by norm_num, ⟨4, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 9 * (967 - 9) + 1 = 8623 := by norm_num
    rw [e] at h
    have hpq : p = 8623 := ((Nat.dvd_prime (by norm_num : Nat.Prime 8623)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (971 - 5) + 1 = 4831 := by norm_num
    rw [e] at h
    have hpq : p = 4831 := ((Nat.dvd_prime (by norm_num : Nat.Prime 4831)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 7 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (977 - 3) + 1 = 37 * (79) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 37 := ((Nat.dvd_prime (by norm_num : Nat.Prime 37)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 79 := ((Nat.dvd_prime (by norm_num : Nat.Prime 79)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 11 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨7, by norm_num, by norm_num, ⟨3, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 7 * (983 - 7) + 1 = 6833 := by norm_num
    rw [e] at h
    have hpq : p = 6833 := ((Nat.dvd_prime (by norm_num : Nat.Prime 6833)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 23 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨5, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 5 * (991 - 5) + 1 = 4931 := by norm_num
    rw [e] at h
    have hpq : p = 4931 := ((Nat.dvd_prime (by norm_num : Nat.Prime 4931)).mp h).resolve_left hp.ne_one
    subst hpq
    decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 5 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · refine ⟨3, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro p hp h
    have e : 3 * (997 - 3) + 1 = 19 * (157) := by norm_num
    rw [e] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    ·
      have hpq : p = 19 := ((Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp h1).resolve_left hp.ne_one
      subst hpq
      decide
    ·
      have hpq : p = 157 := ((Nat.dvd_prime (by norm_num : Nat.Prime 157)).mp h2).resolve_left hp.ne_one
      subst hpq
      decide
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 3 (by norm_num) with h | h <;> omega
  · rcases Nat.Prime.eq_one_or_self_of_dvd ht 2 (by norm_num) with h | h <;> omega
