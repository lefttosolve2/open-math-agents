import OMAReductions.R_oeis_a144135_R1
import Mathlib

-- READY step oeis-a144135.R1.H1 | PR 109994 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a144135

open OMA.S_oeis_a144135

lemma rec2 (m : ℕ) : a (m + 2) =
    (16 * ((m : ℚ) + 3) * a (m + 1) - ((m : ℚ) + 4) * a m) / ((m : ℚ) + 2) := by
  show gegenbauer 2 8 (m + 2) = _
  rw [gegenbauer]
  unfold a
  ring

theorem H1 : ∀ n : ℕ, 4 ≤ n →
    a n = 32 * a (n - 1) - 258 * a (n - 2) + 32 * a (n - 3) - a (n - 4) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have e1 : m + 4 - 1 = m + 3 := by omega
  have e2 : m + 4 - 2 = m + 2 := by omega
  have e3 : m + 4 - 3 = m + 1 := by omega
  have e4 : m + 4 - 4 = m := by omega
  rw [e1, e2, e3, e4]
  have h4 : a (m + 4) =
      (16 * ((m : ℚ) + 5) * a (m + 3) - ((m : ℚ) + 6) * a (m + 2)) / ((m : ℚ) + 4) := by
    have := rec2 (m + 2); push_cast at this
    rw [show m + 4 = m + 2 + 2 by ring, this, show m + 2 + 1 = m + 3 by ring]; ring
  have h3 : a (m + 3) =
      (16 * ((m : ℚ) + 4) * a (m + 2) - ((m : ℚ) + 5) * a (m + 1)) / ((m : ℚ) + 3) := by
    have := rec2 (m + 1); push_cast at this
    rw [show m + 3 = m + 1 + 2 by ring, this, show m + 1 + 1 = m + 2 by ring]; ring
  have h2 := rec2 m
  have p2 : (m : ℚ) + 2 ≠ 0 := by positivity
  have p3 : (m : ℚ) + 3 ≠ 0 := by positivity
  have p4 : (m : ℚ) + 4 ≠ 0 := by positivity
  rw [h4, h3, h2]
  field_simp
  ring

end LB5a144135

theorem OMA.solution : OMA.R_oeis_a144135_R1.H1 := LB5a144135.H1
