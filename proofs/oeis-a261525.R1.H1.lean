import OMAReductions.R_oeis_a261525_R1

-- Step oeis-a261525.R1.H1: hypothesis H1 of reduction oeis-a261525.R1

/-! RESEARCH ATTEMPT (local). Finite check with explicit witnesses. For each 2 <= n <= 22 take consecutive primes q1 < q2 < q3 with q3 - q1 = 2n (largest triple 4751, 4759, 4783). With m = count Prime q1 + 1, Nat.nth_count gives nth Prime (m-1) = q1, and a no-prime-in-the-gap counting lemma (norm_num proves each gap number composite) gives count Prime q3 = m + 1, so nth Prime (m+1) = q3. -/

/-- No primes in `[a, b)` means the prime count does not move between `a` and `b`. -/
theorem OMA.a261525_gap (a b : ℕ) (hab : a ≤ b) (h : ∀ k, a ≤ k → k < b → ¬ k.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [Nat.count_succ_eq_count_iff.2 (h n hn (by omega))]
    exact ih (fun k h1 h2 => h k h1 (by omega))

/-- Three consecutive primes `q1 < q2 < q3` are the `(m-1)`-th, `m`-th and `(m+1)`-th primes. -/
theorem OMA.a261525_window (q1 q2 q3 : ℕ) (h1 : q1.Prime) (h2 : q2.Prime) (h3 : q3.Prime)
    (l1 : q1 < q2) (l2 : q2 < q3)
    (g1 : ∀ k, q1 + 1 ≤ k → k < q2 → ¬ k.Prime) (g2 : ∀ k, q2 + 1 ≤ k → k < q3 → ¬ k.Prime) :
    ∃ m : ℕ, 1 ≤ m ∧ Nat.nth Nat.Prime (m - 1) + (q3 - q1) = Nat.nth Nat.Prime (m + 1) := by
  have c1 : Nat.count Nat.Prime (q1 + 1) = Nat.count Nat.Prime q1 + 1 :=
    Nat.count_succ_eq_succ_count_iff.2 h1
  have c2 : Nat.count Nat.Prime (q2 + 1) = Nat.count Nat.Prime q2 + 1 :=
    Nat.count_succ_eq_succ_count_iff.2 h2
  have e1 := OMA.a261525_gap (q1 + 1) q2 (by omega) g1
  have e2 := OMA.a261525_gap (q2 + 1) q3 (by omega) g2
  refine ⟨Nat.count Nat.Prime q1 + 1, by omega, ?_⟩
  have hm1 : Nat.count Nat.Prime q1 + 1 - 1 = Nat.count Nat.Prime q1 := by omega
  have hm2 : Nat.count Nat.Prime q1 + 1 + 1 = Nat.count Nat.Prime q3 := by omega
  rw [hm1, hm2, Nat.nth_count h1, Nat.nth_count h3]
  omega

theorem OMA.solution : OMA.R_oeis_a261525_R1.H1 := by
  intro n hn hn22
  interval_cases n
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 3 5 7 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 5 7 11 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 23 29 31 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 19 23 29 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 47 53 59 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 83 89 97 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 211 223 227 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 109 113 127 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 317 331 337 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 619 631 641 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 199 211 223 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 1373 1381 1399 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 1123 1129 1151 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 1627 1637 1657 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 4751 4759 4783 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 2557 2579 2591 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 3413 3433 3449 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 4289 4297 4327 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 1321 1327 1361 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 2161 2179 2203 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
  · obtain ⟨m, hm, e⟩ := OMA.a261525_window 2477 2503 2521 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intro k h1 h2; interval_cases k <;> norm_num)
      (by intro k h1 h2; interval_cases k <;> norm_num)
    exact ⟨m, hm, by omega⟩
