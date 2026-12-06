import OMAStatements.S_mo_177018

-- Reduction mo-177018.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_177018_R1

open OMA.S_mo_177018

def H1 : Prop := (∀ (n d : ℕ) (x v : Configuration n d), x ∈ unitCube n d →
      (VisitsEveryConfiguration x v ↔ NoIntegerRelation v))

def H2 : Prop := (∀ (n d : ℕ), 2 ≤ n → 0 < d → ∀ (x v : Configuration n d),
      x ∈ unitCube n d → NoIntegerRelation v →
      (∀ i : Fin n, IsLUB {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
        ∀ j : Fin n, j ≠ i → r ≤ separation (position x v t i) (position x v t j)}
        (Real.sqrt d)) ∧
      IsGLB {vol : ℝ | ∃ t side : ℝ, 0 ≤ t ∧ 0 ≤ side ∧
        FitsInSubcube (position x v t) side ∧ vol = side ^ d} 0)

def H3 : Prop := (∀ (x v : Configuration 2 2), x ∈ unitCube 2 2 →
      MeetsSpeedAndAngleConditions v → ∃ t : ℝ, 0 ≤ t ∧
        2 / 3 ≤ separation (position x v t 0) (position x v t 1))

def H4 : Prop := (MeetsSpeedAndAngleConditions exampleVelocity ∧
      (∀ ε : ℝ, 0 < ε → 0 < volume {x : Configuration 2 2 | x ∈ unitCube 2 2 ∧
        CollisionFree x exampleVelocity ∧ ∀ t : ℝ, 0 ≤ t →
          separation (position x exampleVelocity t 0) (position x exampleVelocity t 1) <
            2 / 3 + ε}) ∧
      0 < volume {x : Configuration 2 2 | x ∈ unitCube 2 2 ∧
        CollisionFree x exampleVelocity ∧ ∀ t : ℝ, 0 ≤ t →
          ¬ FitsInSubcube (position x exampleVelocity t) (1 / 20)})

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_177018.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_177018_R1
