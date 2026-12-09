import OMAReductions.R_oeis_a159708_R1

open OMA.S_oeis_a159708

private def pr (m : ℕ) : Bool := (List.range 93).all fun d => d < 2 || m < d * d || m % d != 0
private lemma ps {m : ℕ} (h : pr m = true) (hm : m < 8649) (h2 : 2 ≤ m) : m.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [pr, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  refine ⟨h2, fun d hd hs hdvd => ?_⟩
  have := Nat.le_sqrt.1 hs
  rcases h d (by nlinarith) with (h | h) | h
  · omega
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)
private abbrev C (a : ℕ) : Prop := 2 ≤ a ∧ pr a ∧ pr (a + 6) ∧ ∀ i < 5, ∃ d < 93, 1 < d ∧ d < a + i + 1 ∧ (a + i + 1) % d = 0
private lemma cs {a : ℕ} (h : C a) (hb : a < 8643) : IsConsecutiveSexyPair a (a + 6) := by
  obtain ⟨h2, u, v, w⟩ := h
  refine ⟨⟨ps u (by omega) h2, ps v (by omega) (by omega), by omega, fun z hz l => ?_⟩, rfl⟩
  by_contra k
  obtain ⟨d, -, x, y, e⟩ := w (z - a - 1) (by omega)
  rw [show a + (z - a - 1) + 1 = z by omega] at y e
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero e) x y hz
private lemma hn {x : ℕ} (h : C x ∨ C (x - 6)) (hb : x < 8643) : x.Prime ∧ HasConsecutiveSexyNeighbor x := by
  obtain h | h := h
  · exact ⟨(cs h hb).1.1, _, _, cs h hb, .inl rfl⟩
  · have e : x - 6 + 6 = x := by have := h.1; omega
    have := cs h (by omega)
    rw [e] at this
    exact ⟨this.1.2.1, _, _, this, .inr rfl⟩
private def P (n : ℕ) := [359, 23, 31, 83, 29, 31, 83, 79, 37, 83, 47, 151, 89, 47, 157, 131, 53, 61, 137, 59, 61, 587, 151, 67, 587, 151, 73, 131, 83, 79, 131, 83, 379, 131, 89, 331, 23, 151, 331, 23, 31, 337, 29, 31, 1033, 167, 37, 271, 47, 23, 271, 47, 23, 31, 53, 29, 31, 59, 61, 37, 659, 47, 151, 233, 47, 151, 83, 53, 61, 83, 59, 61, 89, 23, 67, 251, 23, 31, 233, 29, 31, 233, 83, 37, 233, 47, 433, 239, 47, 433, 131, 53, 61, 131, 59, 61, 137, 271, 67, 23, 151, 73, 23, 31, 79, 29, 31, 991, 167, 37, 541, 47, 251, 151, 47, 251, 151, 53, 61, 157, 59, 61, 163, 353, 67, 271, 353, 73, 277, 23, 79, 433, 23, 31, 439, 29, 31, 151, 353, 37, 151, 47, 571, 157, 47, 167, 163, 53, 23, 433, 59, 23, 31, 131, 29, 31, 131, 73, 37, 83, 47, 577, 83, 47, 1297, 89, 53, 61, 443, 59, 61, 167, 163, 67, 167, 269, 73, 173, 23, 79, 179, 23, 31, 131, 29, 31, 131, 251, 37, 137, 47, 1327, 449, 47, 1867, 677, 53, 61, 503, 59, 61, 167, 131, 67, 167, 131, 73][n - 4094]!
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
theorem OMA.solution : OMA.R_oeis_a159708_R1.H1 := by
  have : ∀ i < 207, (C (P (i + 4094)) ∨ C (P (i + 4094) - 6)) ∧ (C (2 * (i + 4094) - P (i + 4094)) ∨ C (2 * (i + 4094) - P (i + 4094) - 6)) ∧ (C (P (i + 4094)) ∨ C (2 * (i + 4094) - P (i + 4094) - 6)) ∧ P (i + 4094) + 6 < 2 * (i + 4094) - P (i + 4094) := by
    decide +kernel
  intro n hN c
  have := this (n - 4094) (by omega)
  rw [show n - 4094 + 4094 = n by omega] at this
  obtain ⟨a, b, e, f⟩ := this
  have hp := hn a (by omega)
  have hq := hn b (by omega)
  refine ⟨_, _, hp.1, hq.1, by omega, by omega, fun k => ?_, hp.2, hq.2⟩
  rcases e with e | e
  · have := k.2.2.2 _ (cs e (by omega)).1.2.1 (by omega)
    omega
  · have := k.2.2.2 _ (cs e (by omega)).1.1 (by have := e.1; omega)
    have := e.1
    omega
