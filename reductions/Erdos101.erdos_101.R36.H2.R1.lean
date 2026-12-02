import OMAReductions.R_Erdos101_erdos_101_R36
import Mathlib

-- Reduction Erdos101.erdos_101.R36.H2.R1 of step Erdos101.erdos_101.R36.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos101_erdos_101_R36.H2` into:
- `H1`: extraction of a concrete concurrent triple of four-point lines `(L₁, L₂, L₃)` in `B` and a
  pair of centrally perspective triangles `(a₁, a₂, a₃)` and `(b₁, b₂, b₃)` in `S` around every heavy
  pencil center `o ∈ S_heavy`;
- `H2`: Desargues perspective-triangle contradiction core asserting that no arbitrarily large
  five-free planar set `S` with `ε * |S| ^ 2 < |B|` and linear heavy center core `S_heavy ⊆ S`
  admits such perspective triangle pairs obeying Desargues axial collinearity at every `o ∈ S_heavy`.
-/

namespace OMA.R_Erdos101_erdos_101_R36_H2_R1

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Extraction of three distinct four-point lines through each heavy center `o ∈ S_heavy` together
with two distinct points of `S \ {o}` on each ray. -/
def H1 : Prop :=
  ∀ (S S_heavy : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    S_heavy ⊆ S →
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∀ o ∈ S_heavy, 3 ≤ (B.filter (fun L => o ∈ L)).card) →
    ∀ o ∈ S_heavy,
      ∃ L₁ ∈ B, ∃ L₂ ∈ B, ∃ L₃ ∈ B,
        L₁ ≠ L₂ ∧ L₁ ≠ L₃ ∧ L₂ ≠ L₃ ∧
        o ∈ L₁ ∧ o ∈ L₂ ∧ o ∈ L₃ ∧
        ∃ a₁ ∈ S, ∃ b₁ ∈ S, ∃ a₂ ∈ S, ∃ b₂ ∈ S, ∃ a₃ ∈ S, ∃ b₃ ∈ S,
          a₁ ∈ L₁ ∧ b₁ ∈ L₁ ∧ a₂ ∈ L₂ ∧ b₂ ∈ L₂ ∧ a₃ ∈ L₃ ∧ b₃ ∈ L₃ ∧
          a₁ ≠ o ∧ b₁ ≠ o ∧ a₂ ≠ o ∧ b₂ ≠ o ∧ a₃ ≠ o ∧ b₃ ≠ o ∧
          a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ a₃ ≠ b₃

/-- Contradiction core with explicit perspective triangle witnesses at every heavy center
`o ∈ S_heavy` obeying Desargues axial collinearity. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S S_heavy : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      S_heavy ⊆ S →
      6 * ε * (S.card : ℝ) < (S_heavy.card : ℝ) →
      (∀ o ∈ S_heavy,
        2 * ε * (S.card : ℝ) ≤ ((B.filter (fun L => o ∈ L)).card : ℝ) ∧
        3 ≤ (B.filter (fun L => o ∈ L)).card) →
      (∀ o ∈ S_heavy,
        ∃ L₁ ∈ B, ∃ L₂ ∈ B, ∃ L₃ ∈ B,
          L₁ ≠ L₂ ∧ L₁ ≠ L₃ ∧ L₂ ≠ L₃ ∧
          o ∈ L₁ ∧ o ∈ L₂ ∧ o ∈ L₃ ∧
          ∃ a₁ ∈ S, ∃ b₁ ∈ S, ∃ a₂ ∈ S, ∃ b₂ ∈ S, ∃ a₃ ∈ S, ∃ b₃ ∈ S,
            a₁ ∈ L₁ ∧ b₁ ∈ L₁ ∧ a₂ ∈ L₂ ∧ b₂ ∈ L₂ ∧ a₃ ∈ L₃ ∧ b₃ ∈ L₃ ∧
            a₁ ≠ o ∧ b₁ ≠ o ∧ a₂ ≠ o ∧ b₂ ≠ o ∧ a₃ ≠ o ∧ b₃ ≠ o ∧
            a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ a₃ ≠ b₃ ∧
            ∀ q₁₂ q₁₃ q₂₃ : ℝ²,
              q₁₂ ∈ line[ℝ, a₁, a₂] → q₁₂ ∈ line[ℝ, b₁, b₂] →
              q₁₃ ∈ line[ℝ, a₁, a₃] → q₁₃ ∈ line[ℝ, b₁, b₃] →
              q₂₃ ∈ line[ℝ, a₂, a₃] → q₂₃ ∈ line[ℝ, b₂, b₃] →
              Collinear ℝ ({q₁₂, q₁₃, q₂₃} : Set ℝ²)) →
      False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R36.H2 := by
  intro h1 h2 ε hε0 hε12
  obtain ⟨N, hN⟩ := h2 ε hε0 hε12
  refine ⟨N, fun S S_heavy B hSN hnc hB hpair hgt hsub hcard hdeg hdes => ?_⟩
  have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L hL => (hB L).«mp» hL
  have hdeg3 : ∀ o ∈ S_heavy, 3 ≤ (B.filter (fun L => o ∈ L)).card :=
    fun o ho => (hdeg o ho).2
  have htri : ∀ o ∈ S_heavy,
      ∃ L₁ ∈ B, ∃ L₂ ∈ B, ∃ L₃ ∈ B,
        L₁ ≠ L₂ ∧ L₁ ≠ L₃ ∧ L₂ ≠ L₃ ∧
        o ∈ L₁ ∧ o ∈ L₂ ∧ o ∈ L₃ ∧
        ∃ a₁ ∈ S, ∃ b₁ ∈ S, ∃ a₂ ∈ S, ∃ b₂ ∈ S, ∃ a₃ ∈ S, ∃ b₃ ∈ S,
          a₁ ∈ L₁ ∧ b₁ ∈ L₁ ∧ a₂ ∈ L₂ ∧ b₂ ∈ L₂ ∧ a₃ ∈ L₃ ∧ b₃ ∈ L₃ ∧
          a₁ ≠ o ∧ b₁ ≠ o ∧ a₂ ≠ o ∧ b₂ ≠ o ∧ a₃ ≠ o ∧ b₃ ≠ o ∧
          a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ a₃ ≠ b₃ ∧
          ∀ q₁₂ q₁₃ q₂₃ : ℝ²,
            q₁₂ ∈ line[ℝ, a₁, a₂] → q₁₂ ∈ line[ℝ, b₁, b₂] →
            q₁₃ ∈ line[ℝ, a₁, a₃] → q₁₃ ∈ line[ℝ, b₁, b₃] →
            q₂₃ ∈ line[ℝ, a₂, a₃] → q₂₃ ∈ line[ℝ, b₂, b₃] →
            Collinear ℝ ({q₁₂, q₁₃, q₂₃} : Set ℝ²) := by
    intro o ho
    obtain ⟨L₁, hL₁, L₂, hL₂, L₃, hL₃, h12, h13, h23, ho1, ho2, ho3,
      a₁, ha₁S, b₁, hb₁S, a₂, ha₂S, b₂, hb₂S, a₃, ha₃S, b₃, hb₃S,
      ha₁, hb₁, ha₂, hb₂, ha₃, hb₃, ha₁o, hb₁o, ha₂o, hb₂o, ha₃o, hb₃o,
      hab₁, hab₂, hab₃⟩ := h1 S S_heavy B hsub hB_mem hdeg3 o ho
    exact ⟨L₁, hL₁, L₂, hL₂, L₃, hL₃, h12, h13, h23, ho1, ho2, ho3,
      a₁, ha₁S, b₁, hb₁S, a₂, ha₂S, b₂, hb₂S, a₃, ha₃S, b₃, hb₃S,
      ha₁, hb₁, ha₂, hb₂, ha₃, hb₃, ha₁o, hb₁o, ha₂o, hb₂o, ha₃o, hb₃o,
      hab₁, hab₂, hab₃,
      fun q₁₂ q₁₃ q₂₃ =>
        hdes o ho L₁ hL₁ L₂ hL₂ L₃ hL₃ h12 h13 h23 ho1 ho2 ho3
          a₁ a₂ a₃ b₁ b₂ b₃ q₁₂ q₁₃ q₂₃
          ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ ha₁o hb₁o ha₂o hb₂o ha₃o hb₃o hab₁ hab₂ hab₃⟩
  exact hN S S_heavy B hSN hnc hB hpair hgt hsub hcard hdeg htri

end OMA.R_Erdos101_erdos_101_R36_H2_R1
