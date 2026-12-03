import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1

/-!
Dense odd weights at orders divisible by eight (`n = 4 * m` with `m` even) split
by the residue of `w` modulo `4` and the skew-Hadamard boundary case `w = 4 * m - 1`:
1. `H1`: near-Hadamard boundary weight `w = 4 * m - 1` at orders divisible by eight.
2. `H2`: dense weights `w ≡ 1 (mod 4)` at orders divisible by eight.
3. `H3`: interior dense weights `w ≡ 3 (mod 4)` with `w + 1 < 4 * m` at orders divisible by eight.
-/

-- Credit: @LiJiaHua1024

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R1

/-- Near-Hadamard boundary weight `4 * m - 1` at orders divisible by eight. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m % 2 = 0 →
    ∃ W, WeighingMatrix.IsWeighingMatrix (n := 4 * m) (4 * m - 1) W

/-- Dense weights congruent to one modulo four at orders divisible by eight. -/
def H2 : Prop :=
  ∀ m w : ℕ, m % 2 = 0 → w % 4 = 1 → 4 * (m / 2) < w → w ≤ 4 * m →
    ∃ W, WeighingMatrix.IsWeighingMatrix (n := 4 * m) w W

/-- Interior dense weights congruent to three modulo four at orders divisible by eight. -/
def H3 : Prop :=
  ∀ m w : ℕ, m % 2 = 0 → w % 4 = 3 → 4 * (m / 2) < w → w + 1 < 4 * m →
    ∃ W, WeighingMatrix.IsWeighingMatrix (n := 4 * m) w W

theorem main : H1 → H2 → H3 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1.H2 := by
  intro h1 h2 h3 m w hm hw hlo hhi
  by_cases hmod : w % 4 = 1
  · exact h2 m w hm hmod hlo hhi
  · by_cases htop : w = 4 * m - 1
    · rw [htop]
      exact h1 m (by omega) hm
    · exact h3 m w hm (by omega) hlo (by omega)

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R1
