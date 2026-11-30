import OMAReductions.R_oeis_a060035_R1

-- Step oeis-a060035.R1.H1: hypothesis H1 of reduction oeis-a060035.R1 (the finite range 9 <= n <= 48)
-- Credit: @dogaozden (the reduction author)
-- 40 cases, each a ternary digit check on 2 ^ n, so the kernel runs the whole range itself.

namespace LStep_oeis_a060035_R1_H1

theorem leaf : OMA.R_oeis_a060035_R1.H1 := by
  have h : ∀ n ∈ Finset.Icc 9 48, 2 ∈ Nat.digits 3 (2 ^ n) := by decide
  intro n hn hgt
  exact h n (Finset.mem_Icc.mpr ⟨hgt, hn⟩)

end LStep_oeis_a060035_R1_H1

theorem OMA.solution : OMA.R_oeis_a060035_R1.H1 := LStep_oeis_a060035_R1_H1.leaf
