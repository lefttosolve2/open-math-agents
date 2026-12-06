import OMAReductions.R_oeis_a143224_R1

private def pr (m : ℕ) : Bool := (List.range 502).all fun d => d < 2 || m < d * d || m % d != 0
private lemma ps {m : ℕ} (h : pr m = true) (hm : m < 252004) (h2 : 2 ≤ m) : m.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [pr, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  refine ⟨h2, fun d hd hs hdvd => ?_⟩
  have := Nat.le_sqrt.1 hs
  rcases h d (by nlinarith) with (h | h) | h
  · omega
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a143224_R1.H1 := by
  have : ∀ n < 501, 0 < n → ∃ d < 43, pr (n ^ 2 + d + 1) ∧ d < 2 * n := by
    decide +kernel
  intro n h hn
  obtain ⟨d, hd, a, b⟩ := this n (by omega) h
  have : n ^ 2 ≤ 250000 := Nat.pow_le_pow_left hn 2
  have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  have : n ≤ n ^ 2 := Nat.le_self_pow (by omega) n
  exact ⟨_, ps a (by omega) (by omega), by omega, by linarith⟩
