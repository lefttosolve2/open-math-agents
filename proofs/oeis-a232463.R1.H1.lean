import OMAReductions.R_oeis_a232463_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a232463_R1.H1 := by
  have h : ∀ n, n ≤ 300 → 3 < n → ∃ q, q ≤ n ∧ q.Prime ∧ q ≠ 2 ∧ q.primeCounting ≤ q ∧ (n + q.primeCounting - q).Prime ∧ n + q.primeCounting - q ≠ 2 := by decide +kernel
  intro n hn h3
  obtain ⟨q, c, a, b, d, e, f⟩ := h n hn h3
  exact ⟨_, q, e, a, f, b, by omega, c, by omega⟩
