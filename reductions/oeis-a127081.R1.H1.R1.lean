import OMAReductions.R_oeis_a127081_R1

namespace OMA.R_oeis_a127081_R1_H1_R1

open OMA.S_oeis_a127081

/-- A five-dimensional one-sided kissing configuration of size 32. -/
def H1 : Prop :=
  ∃ y : Fin 32 → EuclideanSpace ℝ (Fin 5), IsConfig 4 32 y

/-- Every five-dimensional one-sided kissing configuration has size at most 32. -/
def H2 : Prop :=
  ∀ (k : ℕ) (y : Fin k → EuclideanSpace ℝ (Fin 5)), IsConfig 4 k y → k ≤ 32

theorem main : H1 → H2 → OMA.R_oeis_a127081_R1.H1 := by
  intro h32 upper
  let sizes : Set ℕ := {k | ∃ y : Fin k → EuclideanSpace ℝ (Fin 5), IsConfig 4 k y}
  change sSup sizes = 32
  have hmem : 32 ∈ sizes := h32
  have hbound : ∀ k ∈ sizes, k ≤ 32 := by
    intro k hk
    obtain ⟨y, hy⟩ := hk
    exact upper k y hy
  exact le_antisymm (csSup_le ⟨32, hmem⟩ hbound) (le_csSup ⟨32, hbound⟩ hmem)

end OMA.R_oeis_a127081_R1_H1_R1
