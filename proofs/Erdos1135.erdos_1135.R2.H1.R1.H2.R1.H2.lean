import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1

-- Step Erdos1135.erdos_1135.R2.H1.R1.H2.R1.H2: pure arithmetic hypothesis
-- Credit: @arindale

lemma inc (n t : ℕ) (hn : 3 ≤ n) (ht : t + 1 ≤ n) (ht1 : 1 ≤ t) :
    t ^ 6 * (3 * n - 2 - 2 * t) < (t + 1) ^ 6 * (3 * n - 2 - 2 * (t + 1)) := by
  have hbin : (t + 1) ^ 6 ≥ t ^ 6 + 6 * t ^ 5 := by
    have hb : (t + 1) ^ 6 =
        t ^ 6 + 6 * t ^ 5 + 15 * t ^ 4 + 20 * t ^ 3 + 15 * t ^ 2 + 6 * t + 1 := by
      ring
    rw [hb]
    have hnn : 0 ≤ 15 * t ^ 4 + 20 * t ^ 3 + 15 * t ^ 2 + 6 * t + 1 := by positivity
    nlinarith
  have hC : 3 * n - 2 - 2 * t = (3 * n - 4 - 2 * t) + 2 := by omega
  have hC2 : 3 * n - 2 - 2 * (t + 1) = 3 * n - 4 - 2 * t := by omega
  have hCpos : 0 < 3 * n - 4 - 2 * t := by omega
  have htC : t < 3 * (3 * n - 4 - 2 * t) := by omega
  have ht5 : 0 < t ^ 5 := pow_pos ht1 5
  have h1 : t ^ 6 < 3 * (3 * n - 4 - 2 * t) * t ^ 5 := by
    calc t ^ 6 = t * t ^ 5 := by ring
      _ < (3 * (3 * n - 4 - 2 * t)) * t ^ 5 := Nat.mul_lt_mul_of_pos_right htC ht5
  have h2 : 2 * t ^ 6 < 6 * (3 * n - 4 - 2 * t) * t ^ 5 := by nlinarith
  have hmul : (t ^ 6 + 6 * t ^ 5) * (3 * n - 4 - 2 * t) ≤
      (t + 1) ^ 6 * (3 * n - 4 - 2 * t) := Nat.mul_le_mul_right _ hbin
  rw [hC, hC2]
  calc t ^ 6 * ((3 * n - 4 - 2 * t) + 2) =
        t ^ 6 * (3 * n - 4 - 2 * t) + 2 * t ^ 6 := by ring
    _ < t ^ 6 * (3 * n - 4 - 2 * t) + 6 * (3 * n - 4 - 2 * t) * t ^ 5 := by nlinarith
    _ = (t ^ 6 + 6 * t ^ 5) * (3 * n - 4 - 2 * t) := by ring
    _ ≤ (t + 1) ^ 6 * (3 * n - 4 - 2 * t) := hmul

lemma dec (n s : ℕ) (hn : 3 ≤ n) (hs : s < n) :
    (n - (s + 1)) ^ 6 * (n - 2 + 2 * (s + 1)) < (n - s) ^ 6 * (n - 2 + 2 * s) := by
  by_cases h0 : n - s - 1 = 0
  · have hns : n - s = 1 := by omega
    have hpos : 0 < n - 2 + 2 * s := by omega
    have hz : n - (s + 1) = 0 := by omega
    rw [hz, hns]
    simp only [zero_pow (by norm_num : (6 : ℕ) ≠ 0), one_pow, zero_mul, one_mul]
    exact hpos
  · have ht : (n - s - 1) + 1 ≤ n := by omega
    have ht1 : 1 ≤ n - s - 1 := by omega
    have h := inc n (n - s - 1) hn ht ht1
    have e1 : n - (s + 1) = n - s - 1 := by omega
    have e2 : n - 2 + 2 * (s + 1) = 3 * n - 2 - 2 * (n - s - 1) := by omega
    have e3 : n - s = n - s - 1 + 1 := by omega
    have e4 : n - 2 + 2 * s = 3 * n - 2 - 2 * (n - s - 1 + 1) := by omega
    rw [e1, e2, e3, e4]
    exact h

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1.H2 := by
  intro n s hn hs
  have hn3 : 3 ≤ n := by omega
  have hf0 : 0 < n ^ 6 * (n - 2) :=
    Nat.mul_pos (pow_pos (by omega) 6) (by omega)
  by_cases hsn : s ≤ n
  · have hdec : ∀ s, s < n →
        (n - (s + 1)) ^ 6 * (n - 2 + 2 * (s + 1)) < (n - s) ^ 6 * (n - 2 + 2 * s) :=
      fun s h => dec n s hn3 h
    have key : ∀ s, 1 ≤ s → (n - s) ^ 6 * (n - 2 + 2 * s) < n ^ 6 * (n - 2) := by
      intro s
      induction s with
      | zero => intro hs; omega
      | succ s ih =>
        intro hs
        rcases s with _ | s
        · have h := hdec 0 (by omega)
          simpa using h
        · have hs1 : 1 ≤ s + 1 := by omega
          have ih' := ih hs1
          by_cases hlt : s + 1 < n
          · have hd := hdec (s + 1) hlt
            exact lt_trans hd ih'
          · have h0 : n - (s + 2) = 0 := by omega
            rw [h0]
            simpa using hf0
    exact key s hs
  · have h0 : n - s = 0 := Nat.sub_eq_zero_of_le (le_of_lt (not_le.mp hsn))
    rw [h0]
    simp only [zero_pow (by norm_num : (6 : ℕ) ≠ 0), zero_mul]
    exact hf0
