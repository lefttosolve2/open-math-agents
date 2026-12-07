import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1

-- Earlier proof by Ian Qvist.

open CollatzConjecture

/-! Check a bounded orbit witness only for seeds in the exceptional residue classes. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1.H2 := by
  intro n hlow hhigh hc h3
  have cert : ∀ q : Fin 10, ∀ r ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ),
      1000 ≤ 1024 * q.val + r → 1024 * q.val + r < 10000 →
      (1024 * q.val + r) % 3 ≠ 2 → ∃ t : Fin 301, collatzStep^[t.val] (1024 * q.val + r) = 1 := by
    decide +kernel
  let q : Fin 10 := ⟨n / 1024, by omega⟩
  have hn : 1024 * q.val + n % 1024 = n := by dsimp [q]; omega
  have h := cert q (n % 1024) hc
  rw [hn] at h
  obtain ⟨t, ht⟩ := h hlow hhigh h3
  exact ⟨t, ht⟩
