import OMAStatements.S_oeis_a076635
import Mathlib

open OMA.S_oeis_a076635 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076635.main) := by
  intro h
  have step : ∀ k : ℕ, b 1 (k + 3) = |b 1 (k + 2)| - b 1 (k + 1) ^ 2 := by
    intro k
    rw [b]
    · rfl
    · omega
    · omega
  have h1 : b 1 1 = 1 := by rw [b]; norm_num
  have h2 : b 1 2 = 1 := by rw [b]
  have cyc : ∀ j : ℕ, b 1 (3 * j + 3) = 0 ∧ b 1 (3 * j + 4) = -1 ∧ b 1 (3 * j + 5) = 1 := by
    intro j
    induction j with
    | zero =>
      have e3 : b 1 3 = 0 := by rw [step 0, h2, h1]; norm_num
      have e4 : b 1 4 = -1 := by rw [step 1, e3, h2]; norm_num
      have e5 : b 1 5 = 1 := by rw [step 2, e4, e3]; norm_num
      exact ⟨e3, e4, e5⟩
    | succ j ih =>
      obtain ⟨a3, a4, a5⟩ := ih
      have e3 : b 1 (3 * (j + 1) + 3) = 0 := by
        rw [show 3 * (j + 1) + 3 = (3 * j + 3) + 3 by ring, step,
          show 3 * j + 3 + 2 = 3 * j + 5 by ring, show 3 * j + 3 + 1 = 3 * j + 4 by ring, a5, a4]
        norm_num
      have e4 : b 1 (3 * (j + 1) + 4) = -1 := by
        rw [show 3 * (j + 1) + 4 = (3 * j + 4) + 3 by ring, step,
          show 3 * j + 4 + 2 = 3 * (j + 1) + 3 by ring, show 3 * j + 4 + 1 = 3 * j + 5 by ring, e3, a5]
        norm_num
      have e5 : b 1 (3 * (j + 1) + 5) = 1 := by
        rw [show 3 * (j + 1) + 5 = (3 * j + 5) + 3 by ring, step,
          show 3 * j + 5 + 2 = 3 * (j + 1) + 4 by ring,
          show 3 * j + 5 + 1 = 3 * (j + 1) + 3 by ring, e4, e3]
        norm_num
      exact ⟨e3, e4, e5⟩
  obtain ⟨⟨A, hA⟩, _⟩ := h 1 one_pos
  have hpos := hA (3 * A + 3) (by omega)
  rw [(cyc A).1] at hpos
  exact lt_irrefl 0 hpos
