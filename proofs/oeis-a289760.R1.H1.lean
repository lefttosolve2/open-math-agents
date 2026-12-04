import OMAReductions.R_oeis_a289760_R1
import Mathlib

-- Step oeis-a289760.R1.H1: hypothesis H1 of reduction oeis-a289760.R1
-- Sixth powers mod 13 lie in {0, 1, -1}, so a sum of four of them is never 5 mod 13.

namespace OMAHelp_a2z
end OMAHelp_a2z

theorem OMA.solution : OMA.R_oeis_a289760_R1.H1 := by
  show 13 ∈ {p : ℕ | p.Prime ∧ ∃ r : ZMod 13, ¬ ∃ a b c d : ZMod 13, a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6 = r}
  refine ⟨by norm_num, 5, ?_⟩
  have h6 : ∀ a : ZMod 13, a ^ 6 = 0 ∨ a ^ 6 = 1 ∨ a ^ 6 = -1 := by decide
  rintro ⟨a, b, c, d, h⟩
  rcases h6 a with ha | ha | ha <;> rcases h6 b with hb | hb | hb <;>
    rcases h6 c with hc | hc | hc <;> rcases h6 d with hd | hd | hd <;>
    rw [ha, hb, hc, hd] at h <;> revert h <;> decide
