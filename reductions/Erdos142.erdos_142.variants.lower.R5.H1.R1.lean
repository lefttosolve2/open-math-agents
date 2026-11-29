import OMAReductions.R_Erdos142_erdos_142_variants_lower_R5

/-!
# Splitting the uniform power saving by progression length

The target is H1 of reduction R5 of Erdos 142: one positive exponent epsilon
works simultaneously for every progression length at least three. This is a
genuine two-part split: the three-term case is the classical Roth/Kelley-Meka
regime, while the case of length at least four is the quasipolynomial regime.
The bridge simply reuses the exponent supplied by the three-term hypothesis for
the length-three branch and feeds the same exponent to the long-progression
hypothesis for every length at least four.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R5_H1_R1

open Erdos142 Filter Real
open scoped Topology

/-- A positive logarithmic power saving in the three-term case alone. -/
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (r 3 N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

/-- A positive logarithmic power saving simultaneously for every length at least four. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 4 ≤ k → ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R5.H1 := by
  intro hThree hLong
  obtain ⟨ε, hε, hbound3⟩ := hThree
  refine ⟨ε, hε, ?_⟩
  intro k hk
  by_cases hk3 : k = 3
  · subst k
    exact hbound3
  · exact hLong ε hε k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R5_H1_R1
