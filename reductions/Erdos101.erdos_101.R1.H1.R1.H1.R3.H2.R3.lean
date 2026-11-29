import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R1.H1.R1.H1.R3.H2.R3`)

The step concerns a planar set `W` with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality for `W` available as a premise; the glue discharges it
from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality for `W` as a premise. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      (5 ≤ W.card → (linesWithPointsFor 4 (W : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (W : Set ℝ²)).ncard) →
    B ⊆ W → (B.card : ℝ)^2 ≤ (C : ℝ) * W.card →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ)^2 ≤ A.card →
      (∀ L ∈ A, (∀ q ∈ B, q ∉ L) ∧
        ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
          p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
          L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
          ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
            ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
            ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
            line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
            line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
            line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3.H2 := by
  intro h1 h2 C η hη
  obtain ⟨d, c, hc, N, h⟩ := h2 C η hη
  exact ⟨d, c, hc, N, fun W B hN hcap => h W B hN hcap (fun h5 => h1 W h5 hcap)⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3
