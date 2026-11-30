import FormalConjectures.ErdosProblems.«322»

/-! Reduction of Erdős Problem 322 by induction on the exponent.  Mahler's cube construction is
the base case; the remaining input is a uniform exponent-lifting principle for positive-power
growth of the representation count.  This is complementary to the case split in R1. -/

namespace OMA.R_Erdos322_erdos_322_R2

/-- Base case `k = 3`: representation counts as sums of three cubes have positive-power growth
along infinitely many integers. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), {n : ℕ | (n : ℝ) ^ c < Erdos322.representationCount 3 n}.Infinite

/-- Exponent lifting: positive-power growth for sums of `k` many `k`th powers can be lifted to
sums of `k + 1` many `(k + 1)`th powers. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    (∃ c > (0 : ℝ), {n : ℕ | (n : ℝ) ^ c < Erdos322.representationCount k n}.Infinite) →
    ∃ c > (0 : ℝ), {n : ℕ | (n : ℝ) ^ c < Erdos322.representationCount (k + 1) n}.Infinite

theorem main : H1 → H2 → type_of% @Erdos322.erdos_322 := by
  intro hbase hstep k hk
  have hall : ∀ j : ℕ, ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < Erdos322.representationCount (3 + j) n}.Infinite := by
    intro j
    induction j with
    | zero => simpa [H1] using hbase
    | succ j ih => exact hstep (3 + j) (by omega) ih
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = 3 + j := ⟨k - 3, by omega⟩
  exact hall j

end OMA.R_Erdos322_erdos_322_R2
