import OMAReductions.R_OeisA108301_conjecture_R1

/-!
Step OeisA108301.conjecture.R1.H2. For `k ≥ 2`, `2 ^ 2 ^ k ≡ 6 (mod 10)` (true for `k = 2`, and
`6 ^ 2 ≡ 6`), so the Fermat number `2 ^ 2 ^ n + 1` ends in the digit `7` and its decimal digit sum
`a n` is at least `7 ≥ 2`.
-/

theorem OMA.solution : OMA.R_OeisA108301_conjecture_R1.H2 := by
  intro n hn
  have h6 : ∀ k : ℕ, 2 ≤ k → 2 ^ 2 ^ k % 10 = 6 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k _ ih =>
      obtain ⟨q, hq⟩ : ∃ q, 2 ^ 2 ^ k = 10 * q + 6 := ⟨2 ^ 2 ^ k / 10, by omega⟩
      rw [pow_succ, pow_mul, hq]
      ring_nf
      omega
  have h7 : (2 ^ 2 ^ n + 1) % 10 = 7 := by
    have := h6 n (by omega)
    omega
  unfold OeisA108301.a
  rw [Nat.digits_def' (by norm_num) (by positivity), List.sum_cons]
  omega
