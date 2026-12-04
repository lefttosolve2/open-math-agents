import OMAReductions.R_oeis_a073316_R1
import Mathlib

-- Step oeis-a073316.R1.H1
-- Credit: @faddat

namespace OMA.A073316Step

theorem key : ∀ n, n < 26 → ∀ j, j < n → 1 ≤ j →
    ∃ d, d < 2 * n ∧ 0 < d ∧ (2 * j + d).Prime ∧ (2 * n + d).Prime := by
  decide +kernel

end OMA.A073316Step

theorem OMA.solution : OMA.R_oeis_a073316_R1.H1 := by
  unfold OMA.R_oeis_a073316_R1.H1
  intro n hn _ j hj hjn
  obtain ⟨d, h1, h2, h3, h4⟩ := OMA.A073316Step.key n (by omega) j hjn hj
  exact ⟨d, h2, h1, h3, h4⟩
