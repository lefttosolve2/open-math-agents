import OMAReductions.R_oeis_a338686_R1

-- Step oeis-a338686.R1.H1: the finite range 1 <= n <= 200 of reduction oeis-a338686.R1
-- Credit: @dogaozden (the reduction author)
-- Every 1 <= n <= 200 is x^5 + y^2 + z^2 / 7 with y >= 1 and z >= 2. The kernel runs the search:
-- x <= 2 (3^5 > 200), y <= 14, z <= 37 (the largest witnesses a search outside Lean finds), so the bounds are not slack.

namespace LStep_oeis_a338686_R1_H1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem leaf : OMA.R_oeis_a338686_R1.H1 := by
  have h : ∀ n ∈ Finset.Icc 1 200, ∃ x ∈ Finset.range 3, ∃ y ∈ Finset.Icc 1 14,
      ∃ z ∈ Finset.Icc 2 37, x ^ 5 + y ^ 2 + z ^ 2 / 7 = n := by decide
  intro n hn hn0
  obtain ⟨x, hx, y, hy, z, hz, heq⟩ := h n (Finset.mem_Icc.mpr ⟨hn0, hn⟩)
  exact ⟨x, y, z, (Finset.mem_Icc.mp hy).1, (Finset.mem_Icc.mp hz).1, heq⟩

end LStep_oeis_a338686_R1_H1

theorem OMA.solution : OMA.R_oeis_a338686_R1.H1 := LStep_oeis_a338686_R1_H1.leaf
