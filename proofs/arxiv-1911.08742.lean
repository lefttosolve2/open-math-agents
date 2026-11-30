import OMAStatements.S_arxiv_1911_08742
import Mathlib

-- Counterexample: a₁ = a₂ = 3, b₁ = b₂ = 1, a₃ = 1, b₃ = 2, p = 3. All hypotheses hold, but
-- f₃ = (3x + 1) + 2 (3y + 1) = 3 (x + 2y + 1) is always divisible by 3. The paper's proof
-- assumes gcd(a₁, a₂) = 1, which is not among the hypotheses.

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_08742.main) := by
  intro h
  obtain ⟨x, y, -, -, h3⟩ := h 3 1 3 1 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide)
    (Or.inr ⟨by decide, by decide⟩) 3 Nat.prime_three
  exact h3 ⟨x + 2 * y + 1, by push_cast; ring⟩
