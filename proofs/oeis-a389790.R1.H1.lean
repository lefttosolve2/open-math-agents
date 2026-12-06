import OMAReductions.R_oeis_a389790_R1

private def pr (m : ℕ) : Bool := (List.range 38).all fun d => d < 2 || m < d * d || m % d != 0
private lemma ps {m : ℕ} (h : pr m = true) (hm : m < 1444) (h2 : 2 ≤ m) : m.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [pr, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  refine ⟨h2, fun d hd hs hdvd => ?_⟩
  have := Nat.le_sqrt.1 hs
  rcases h d (by nlinarith) with (h | h) | h
  · omega
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)
private abbrev N (r t : ℕ) : Prop := pr t ∧ r < t ∧ t ≤ r + 19 ∧ ∀ i < 19, r + i + 1 < t → ∃ d < 38, 1 < d ∧ d < r + i + 1 ∧ (r + i + 1) % d = 0
private lemma nx {r t : ℕ} (h : N r t) (hb : t < 1444) (h2 : 2 ≤ t) : OMA.S_oeis_a389790.IsNextPrime r t :=
  ⟨ps h.1 hb h2, h.2.1, fun s a b => by
    obtain ⟨d, -, x, y, z⟩ := h.2.2.2 (s - r - 1) (by have := h.2.2.1; omega) (by omega)
    rw [show r + (s - r - 1) + 1 = s by omega] at y z
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero z) x y⟩
private def P (n : ℕ) := [7, 31, 29, 3, 41, 5, 13, 43, 7, 17, 61, 11, 19, 3, 13, 5, 61, 17, 7, 3, 19, 5, 31, 53, 7, 3, 61, 5, 53, 29, 7, 3, 59, 5, 71, 23, 3, 157, 5, 11, 137, 7, 13, 31, 11, 3, 131, 5, 19, 31, 7, 29, 3, 11, 5, 31, 13, 7, 23, 17, 11, 31, 3, 13, 5, 47, 17, 7, 67, 19, 11, 29, 43, 13, 3, 31, 5, 43, 29, 7, 37, 59, 3, 41, 5, 13, 43, 7, 17, 167, 3, 19, 5, 13, 151, 7, 3, 37, 5, 19, 3, 7, 5, 43, 3, 7, 5, 13, 11, 7, 17, 13, 3, 19, 5, 13, 29, 7, 17, 113, 3, 19, 5, 13, 73, 7, 3, 67, 5, 19, 3, 7, 5, 131, 3, 7, 5, 13, 11, 7, 3, 13, 5, 19, 17, 3, 29, 5, 3, 107, 5, 13, 23, 7, 17, 3, 11, 5, 41, 13, 7, 37, 17, 11, 31, 19, 3, 23, 5, 17, 23, 7, 3, 79, 5, 3, 47, 5, 31, 89, 3, 29, 5, 11, 73, 7, 3, 127, 5, 17, 3, 7, 5, 41, 11, 7, 31, 3, 11, 5, 17, 13, 7, 19, 17, 3, 29, 5, 13, 89, 3, 17, 5, 11, 19, 7, 13, 3, 11, 5, 31, 13, 7, 29, 17, 11, 3][n - 474]!
private def Q (n g h : ℕ) := (2 * n - 2 * P n - g - h) / 2
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
theorem OMA.solution : OMA.R_oeis_a389790_R1.H1 := by
  have : ∀ n < 701, 474 ≤ n → ∃ g < 19, ∃ h < 19, pr (P n) ∧ N (P n) (P n + g) ∧ 2 ≤ P n ∧ P n ≤ Q n g h ∧ 2 * Q n g h + h + 2 * P n + g = 2 * n ∧ P n < 168 ∧ pr (Q n g h) ∧ N (Q n g h) (Q n g h + h) := by
    decide +kernel
  intro n hn c
  obtain ⟨g, hg, h, hh, a, b, e, f, i, l, j, k⟩ := this n (by omega) c
  exact ⟨_, _, _, _, ps a (by omega) e, ps j (by omega) (by omega), f, nx b (by omega) (by omega), nx k (by omega) (by omega), by omega⟩
