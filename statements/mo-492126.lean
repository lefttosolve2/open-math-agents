import Mathlib

/-! Source: https://mathoverflow.net/questions/492126 -/

namespace OMA.S_mo_492126

/-- On each of the two copies of the natural numbers, atom n has mass
`(1/2) / 2^(n+1)`. Input coordinates are the values of the function times
their atom masses. The two output atoms each have mass 1/2 and are written
in the same mass coordinates. -/
noncomputable def atom (n : ℕ) : ℝ := (1 / 2) / 2 ^ (n + 1)

def MemL1 (x : ℕ → ℝ) : Prop := Summable fun n => |x n|

noncomputable def inputNorm (x y : ℕ → ℝ) : ℝ :=
  (∑' n, |x n|) + ∑' n, |y n|

noncomputable def outputNorm (z : ℝ × ℝ) : ℝ := |z.1| + |z.2|

/-- At index n, use the symmetric two-by-two stochastic matrix whose
diagonal entries are 1 - t(n). -/
noncomputable def applyKernel (t x y : ℕ → ℝ) : ℝ × ℝ :=
  ((∑' n, ((1 - t n) * x n + t n * y n)), (∑' n, (t n * x n + (1 - t n) * y n)))

theorem main :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n ∧ t n < 1) ∧
      applyKernel t atom atom = (1 / 2, 1 / 2) ∧
      {z | ∃ x y, MemL1 x ∧ MemL1 y ∧ inputNorm x y < 1 ∧ applyKernel t x y = z} =
        {z | outputNorm z < 1} ∧
      ∃ z : ℝ × ℝ, ∀ x y, MemL1 x → MemL1 y →
         applyKernel t x y = z → inputNorm x y ≠ outputNorm z := by sorry

end OMA.S_mo_492126
