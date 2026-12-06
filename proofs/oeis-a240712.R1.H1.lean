import OMAReductions.R_oeis_a240712_R1

open OMA.S_oeis_a240712 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
theorem OMA.solution : OMA.R_oeis_a240712_R1.H1 := by
  have : ∀ n < 301, 4 < n → ∃ p < 48, p ≤ 2 * n - p ∧ p ≤ 2 * n ∧ (p.Prime ∧ ((p + 6).Prime ∨ (p + 12).Prime ∨ (p - 6).Prime ∨ (p - 12).Prime)) ∧ (2 * n - p).Prime ∧ ((2 * n - p + 6).Prime ∨ (2 * n - p + 12).Prime ∨ (2 * n - p - 6).Prime ∨ (2 * n - p - 12).Prime) := by
    decide +kernel
  intro n h c
  obtain ⟨p, -, a, b, d, e⟩ := this n (by omega) c
  exact ⟨p, _, d, e, a, by omega⟩
