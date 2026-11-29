import OMAReductions.R_oeis_a109925_R1

-- Step oeis-a109925.R1.H1: hypothesis H1 of reduction oeis-a109925.R1
-- Credit: @rubencampanacho

open OMA.S_oeis_a109925

private lemma not_erdos_of_dvd {n r d : ℕ} (hr : 1 ≤ r) (hpow : 2 ^ r < n)
    (hd1 : 2 ≤ d) (hdlt : d < n - 2 ^ r) (hdvd : (n - 2 ^ r) % d = 0) :
    n ∉ erdosSet := by
  intro hn
  have hp : (n - 2 ^ r).Prime := hn.2 r hr hpow
  have hdiv : d ∣ n - 2 ^ r := Nat.dvd_of_mod_eq_zero hdvd
  rcases hp.eq_one_or_self_of_dvd d hdiv with h1 | hself
  · omega
  · omega

private def witArr : Array (ℕ × ℕ) :=
  #[(0, 0), (0, 0), (0, 0), (0, 0), (1, 7), (2, 7), (3, 11), (2, 13), (1, 11), (5, 11), (4, 13), (1, 7), (2, 7), (1, 13), (3, 7), (8, 11), (1, 17), (3, 11), (1, 7), (1, 11), (2, 13), (3, 7), (2, 11), (1, 19), (2, 17), (1, 7), (1, 13), (3, 19), (2, 23), (4, 11), (1, 11), (1, 23), (1, 7), (1, 17), (3, 13), (3, 7), (4, 13), (2, 19), (3, 31), (1, 7), (2, 7), (1, 11), (1, 19), (5, 19), (1, 31), (1, 29), (1, 7), (2, 7), (6, 13), (3, 7), (1, 17), (2, 23), (1, 11), (1, 7), (1, 23), (2, 11), (2, 19), (3, 17), (2, 17), (2, 13), (1, 7), (1, 19), (4, 11), (1, 11), (3, 41), (1, 13), (2, 11), (1, 7), (2, 7), (3, 31), (3, 7), (9, 23), (1, 41), (2, 31), (1, 7), (1, 31), (2, 29), (1, 23), (1, 13), (4, 23), (1, 19), (1, 7), (2, 7), (2, 41), (1, 17), (1, 11), (3, 13), (1, 43), (1, 7), (2, 7), (6, 11), (1, 13), (1, 47), (5, 47), (2, 19), (1, 7), (1, 11), (1, 37), (2, 13), (1, 19), (1, 23), (1, 17), (1, 7), (1, 29), (1, 13), (2, 29), (1, 31), (1, 11), (3, 17), (1, 7), (2, 7), (2, 13), (3, 7), (1, 41), (2, 47), (6, 19), (1, 7), (1, 13), (1, 11), (3, 7), (2, 23), (2, 11), (3, 19), (1, 7), (2, 7), (1, 53), (2, 17), (3, 11), (4, 11), (1, 11), (1, 7), (2, 7), (1, 29), (3, 7), (1, 37), (1, 17), (3, 61), (1, 7), (2, 7), (1, 47)]

private lemma mod30_check :
    ∀ k : Fin 140,
      let n := 30 * k.1 + 15
      let p := witArr[k.1]!
      n = 15 ∨ n = 45 ∨ n = 75 ∨ n = 105 ∨
        (1 ≤ p.1 ∧ 2 ^ p.1 < n ∧ 2 ≤ p.2 ∧ p.2 < n - 2 ^ p.1 ∧ (n - 2 ^ p.1) % p.2 = 0) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a109925_R1.H1 := by
  intro n hn hle
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hn2 : 2 < n := hn.1
  by_cases hsmall : n ≤ 21
  · interval_cases n
    · exfalso; have := hn.2 1 (by decide) (by norm_num); exact absurd this (by norm_num)
    · left; rfl
    · exfalso; have := hn.2 2 (by decide) (by norm_num); exact absurd this (by norm_num)
    · exfalso; exact not_erdos_of_dvd (r := 1) (d := 2) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) hn
    · right; left; rfl
    · exfalso; exact not_erdos_of_dvd (r := 1) (d := 2) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) hn
    · exfalso; have := hn.2 3 (by decide) (by norm_num); exact absurd this (by norm_num)
    · exfalso; exact not_erdos_of_dvd (r := 1) (d := 2) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) hn
    · exfalso; exact not_erdos_of_dvd (r := 1) (d := 3) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) hn
    · exfalso; exact not_erdos_of_dvd (r := 1) (d := 2) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) hn
    · exfalso; exact not_erdos_of_dvd (r := 2) (d := 3) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) hn
    · exfalso; exact not_erdos_of_dvd (r := 1) (d := 2) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) hn
    · right; right; left; rfl
    · exfalso; exact not_erdos_of_dvd (r := 1) (d := 2) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) hn
    · exfalso; have := hn.2 4 (by decide) (by norm_num); exact absurd this (by norm_num)
    · exfalso; exact not_erdos_of_dvd (r := 1) (d := 2) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) hn
    · exfalso; exact not_erdos_of_dvd (r := 2) (d := 3) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) hn
    · exfalso; exact not_erdos_of_dvd (r := 1) (d := 2) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) hn
    · right; right; right; left; rfl
  have h22 : 22 ≤ n := by omega
  by_cases h2 : n % 2 = 0
  · exfalso; exact not_erdos_of_dvd (r := 1) (d := 2) (by decide) (by norm_num; omega) (by decide) (by norm_num; omega) (by norm_num; omega) hn
  by_cases h3a : n % 3 = 2
  · exfalso; exact not_erdos_of_dvd (r := 1) (d := 3) (by decide) (by norm_num; omega) (by decide) (by norm_num; omega) (by norm_num; omega) hn
  by_cases h3b : n % 3 = 1
  · exfalso; exact not_erdos_of_dvd (r := 2) (d := 3) (by decide) (by norm_num; omega) (by decide) (by norm_num; omega) (by norm_num; omega) hn
  by_cases h5a : n % 5 = 2
  · exfalso; exact not_erdos_of_dvd (r := 1) (d := 5) (by decide) (by norm_num; omega) (by decide) (by norm_num; omega) (by norm_num; omega) hn
  by_cases h5b : n % 5 = 4
  · exfalso; exact not_erdos_of_dvd (r := 2) (d := 5) (by decide) (by norm_num; omega) (by decide) (by norm_num; omega) (by norm_num; omega) hn
  by_cases h5c : n % 5 = 3
  · exfalso; exact not_erdos_of_dvd (r := 3) (d := 5) (by decide) (by norm_num; omega) (by decide) (by norm_num; omega) (by norm_num; omega) hn
  by_cases h5d : n % 5 = 1
  · exfalso; exact not_erdos_of_dvd (r := 4) (d := 5) (by decide) (by norm_num; omega) (by decide) (by norm_num; omega) (by norm_num; omega) hn
  have h30 : n % 30 = 15 := by omega
  let k : Fin 140 := ⟨n / 30, by omega⟩
  have hnk : 30 * k.1 + 15 = n := by dsimp [k]; omega
  have hcov := mod30_check k
  dsimp only at hcov
  rw [hnk] at hcov
  rcases hcov with h15 | h45 | h75 | h105 | ⟨hr, hpow, hd1, hdlt, hdvd⟩
  · right; right; left; exact h15
  · right; right; right; right; left; exact h45
  · right; right; right; right; right; left; exact h75
  · right; right; right; right; right; right; exact h105
  · exfalso; exact not_erdos_of_dvd hr hpow hd1 hdlt hdvd hn
