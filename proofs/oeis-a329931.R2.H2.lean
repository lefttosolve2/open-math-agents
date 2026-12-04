import OMAReductions.R_oeis_a329931_R2

open OMA.S_oeis_a329931

/- For `4 ≤ n < 14` the prime just below `n ^ 3` and its base-`n` reversal are small
enough to compare directly. -/
private lemma below (n p r : ℕ) (hp : p.Prime) (hle : p ≤ n ^ 3 - 1)
    (hgap : ∀ k, p < k → k ≤ n ^ 3 - 1 → ¬ k.Prime)
    (hrev : Nat.ofDigits n (Nat.digits n p).reverse = r) (hr : r < p) : a n < P n := by
  have hP : P n = p := by
    unfold P
    exact (Nat.findGreatest_eq_iff).2 ⟨hle, fun _ => hp, fun k hk hk' => hgap k hk hk'⟩
  unfold a
  rw [hP, hrev]
  exact hr

theorem OMA.solution : OMA.R_oeis_a329931_R2.H2 := by
  intro n hn1 hn2
  interval_cases n
  · exact below 4 61 31 (by norm_num) (by norm_num)
      (by intro k hk hle; interval_cases k <;> norm_num) (by decide) (by norm_num)
  · exact below 5 113 89 (by norm_num) (by norm_num)
      (by intro k hk hle; interval_cases k <;> norm_num) (by decide) (by norm_num)
  · exact below 6 211 71 (by norm_num) (by norm_num)
      (by intro k hk hle; interval_cases k <;> norm_num) (by decide) (by norm_num)
  · exact below 7 337 97 (by norm_num) (by norm_num)
      (by intro k hk hle; interval_cases k <;> norm_num) (by decide) (by norm_num)
  · exact below 8 509 383 (by norm_num) (by norm_num)
      (by intro k hk hle; interval_cases k <;> norm_num) (by decide) (by norm_num)
  · exact below 9 727 647 (by norm_num) (by norm_num)
      (by intro k hk hle; interval_cases k <;> norm_num) (by decide) (by norm_num)
  · exact below 10 997 799 (by norm_num) (by norm_num)
      (by intro k hk hle; interval_cases k <;> norm_num) (by decide) (by norm_num)
  · exact below 11 1327 967 (by norm_num) (by norm_num)
      (by intro k hk hle; interval_cases k <;> norm_num) (by decide) (by norm_num)
  · exact below 12 1723 1151 (by norm_num) (by norm_num)
      (by intro k hk hle; interval_cases k <;> norm_num) (by decide) (by norm_num)
  · exact below 13 2179 1507 (by norm_num) (by norm_num)
      (by intro k hk hle; interval_cases k <;> norm_num) (by decide) (by norm_num)
