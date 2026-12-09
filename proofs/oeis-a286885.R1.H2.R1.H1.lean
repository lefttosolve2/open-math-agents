import OMAReductions.R_oeis_a286885_R1_H2_R1

private def pr (m : ℕ) : Bool := (List.range 110).all fun d => d < 2 || m < d * d || m % d != 0
private lemma ps {m : ℕ} (h : pr m = true) (hm : m < 12100) (h2 : 2 ≤ m) : m.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [pr, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  refine ⟨h2, fun d hd hs hdvd => ?_⟩
  have := Nat.le_sqrt.1 hs
  rcases h d (by nlinarith) with (h | h) | h
  · omega
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)

private def rt (m : ℕ) : ℕ := [64, 32, 16, 8, 4, 2, 1].foldl (fun r b => if (r + b) * (r + b) ≤ m then r + b else r) 0
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a286885_R1_H2_R1.H1 := by
  have : ∀ n < 2001, 0 < n → pr (6 * n + 1) ∨ ∃ z < 15, ∃ y < 64, rt (6 * n + 1 - 3 * y ^ 2 - 54 * z ^ 2) ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1 := by
    decide +kernel
  intro n h c hn
  obtain p | ⟨z, -, y, -, f⟩ := this n (by omega) h
  · exact (c (ps p (by omega) (by omega))).elim
  · exact ⟨_, y, z, f⟩
