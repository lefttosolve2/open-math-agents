import OMAStatements.S_oeis_a289411

open OMA.S_oeis_a289411

private lemma ds (q d : ℕ) (hd : d < 10) : A007953 (10 * q + d) = A007953 q + d := by
  unfold A007953
  rcases Nat.eq_zero_or_pos (10 * q + d) with h | h
  · have : q = 0 := by omega
    have : d = 0 := by omega
    subst_vars; simp
  · rw [Nat.digits_def' (b := 10) (by norm_num) h,
      show (10 * q + d) % 10 = d by omega, show (10 * q + d) / 10 = q by omega, List.sum_cons]
    omega

private def g (n : ℕ) : ℤ := (A007953 (5 * n) : ℤ) - A007953 n

private lemma gs (q d : ℕ) (hd : d < 10) :
    g (10 * q + d) = g q + ((d / 2 : ℕ) : ℤ) + 5 * ((d % 2 : ℕ) : ℤ) - d := by
  unfold g
  have e1 := ds (5 * q + d / 2) (5 * (d % 2)) (by omega)
  have e2 := ds (5 * q / 10) ((5 * q) % 10 + d / 2) (by omega)
  have e3 := ds (5 * q / 10) ((5 * q) % 10) (by omega)
  have e4 := ds q d hd
  rw [← show 5 * q = 10 * (5 * q / 10) + (5 * q) % 10 by omega] at e3
  rw [show 5 * (10 * q + d) = 10 * (5 * q + d / 2) + 5 * (d % 2) by omega, e1,
    show 5 * q + d / 2 = 10 * (5 * q / 10) + ((5 * q) % 10 + d / 2) by omega, e2, e3, e4]
  omega

private lemma gc : ∀ k j : ℕ, j < 10 ^ k → g (10 ^ k - 1 - j) = -g j
  | 0, j, hj => by
    have : j = 0 := by simpa using hj
    subst this; simp [g, A007953]
  | k + 1, j, hj => by
    rw [show 10 ^ (k + 1) = 10 * 10 ^ k by ring] at hj ⊢
    have s1 := gs (10 ^ k - 1 - j / 10) (9 - j % 10) (by omega)
    have s2 := gs (j / 10) (j % 10) (by omega)
    rw [← show 10 * 10 ^ k - 1 - j = 10 * (10 ^ k - 1 - j / 10) + (9 - j % 10) by omega] at s1
    rw [← show j = 10 * (j / 10) + j % 10 by omega] at s2
    have := gc k (j / 10) (by omega)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a289411.main := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hP : 10 ^ (m + 1) = 2 * (5 * 10 ^ m) := by ring
  have hpos : 0 < 5 * 10 ^ m := by positivity
  rw [show 10 ^ (m + 1) / 2 - 1 = 5 * 10 ^ m - 1 by omega]
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have h0 := ih (by omega)
    have as (n : ℕ) : a (n + 1) = a n + Int.sign (g (n + 1)) := Finset.sum_range_succ _ _
    have s1 := as (5 * 10 ^ m - 1 - (i + 1))
    rw [← show 5 * 10 ^ m - 1 - i = 5 * 10 ^ m - 1 - (i + 1) + 1 by omega] at s1
    have s2 := as (5 * 10 ^ m - 1 + i)
    have hc := gc (m + 1) (5 * 10 ^ m - 1 + i + 1) (by omega)
    rw [show 10 ^ (m + 1) - 1 - (5 * 10 ^ m - 1 + i + 1) = 5 * 10 ^ m - 1 - i by omega] at hc
    rw [hc, Int.sign_neg] at s1
    rw [show 5 * 10 ^ m - 1 + (i + 1) = 5 * 10 ^ m - 1 + i + 1 by omega, s2]
    linarith
