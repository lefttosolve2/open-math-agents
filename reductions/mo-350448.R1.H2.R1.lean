import OMAReductions.R_mo_350448_R1

-- Reduction mo-350448.R1.H2.R1 of step mo-350448.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Squared-Bound Reduction for Sidon Sets in Finite Groups (`mo-350448`)

Eliminates `ℝ`, `Real.sqrt`, and the real constant `c > 0` from `OMA.R_mo_350448_R1.H2`,
reducing `c * Real.sqrt (Fintype.card G) ≤ Sid G` to the pure natural-number inequality
`Fintype.card G ≤ K * Sid G ^ 2`.
-/

namespace OMA.R_mo_350448_R1_H2_R1

open OMA.S_mo_350448

def H1 : Prop :=
  (∃ K : ℕ, 1 ≤ K ∧ ∀ (G : Type) [Group G] [Fintype G],
    (∀ H : Subgroup G, H.index ≤ 2 → ¬ ∀ x y : H, x * y = y * x) →
      Fintype.card G ≤ K * Sid G ^ 2) →
  (∃ c : ℝ, 0 < c ∧ ∀ (G : Type) [Group G] [Fintype G],
    (∀ H : Subgroup G, H.index ≤ 2 → ¬ ∀ x y : H, x * y = y * x) →
      c * Real.sqrt (Fintype.card G) ≤ (Sid G : ℝ))

def H2 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ (G : Type) [Group G] [Fintype G],
    (∀ H : Subgroup G, H.index ≤ 2 → ¬ ∀ x y : H, x * y = y * x) →
      Fintype.card G ≤ K * Sid G ^ 2

theorem main : H1 → H2 → OMA.R_mo_350448_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_mo_350448_R1_H2_R1
