import OMAReductions.R_InscribedSquare_inscribed_square_problem_R2

-- Credit: @Oceanswave

/-!
# `SO(2)`-Rotation Extremal Normalization & Integer-Radius Reduction for Smooth Annular Square Peg

`InscribedSquare.inscribed_square_problem.R2.H3` asks that for every real outer radius `R > 1`,
there exists `c > 0` such that every smooth Jordan curve `α : Circle → ℝ²` bounding a bounded
connected open domain `V` with `frontier V = Set.range α` and `ball 0 1 ⊆ V ⊆ ball 0 R` admits
an inscribed square of side length `‖b‖ ≥ c`.

Because `Set.range α = frontier V` is compact, nonempty, disjoint from `V ⊇ ball 0 1`, and
contained in `closure V ⊆ closedBall 0 R`, the norm attains its maximum `r ∈ [1, R]` at some
point `p ∈ Set.range α`. Rotating `ℝ²` by the orientation-preserving isometry `φ ∈ SO(2)`
sending `p` to `!₂[r, 0]` preserves smoothness, connectivity, the annular containment
`ball 0 1 ⊆ V' ⊆ ball 0 R`, and inscribed squares (including their side lengths and the
quarter-turn `!₂[-b 1, b 0]`), while monotonicity in `R` reduces arbitrary real radii `R > 1`
to integer radii `m ≥ 2`:
* `H1`: **`SO(2)`-Rotation & Extremal-Radius Normalization**: every smooth annular curve `(α, V)`
  admits an orientation-preserving isometric image `(α', V')` with maximal-norm point `!₂[r, 0]`
  (`1 ≤ r ≤ R`), `∀ x ∈ Set.range α', 1 ≤ ‖x‖ ∧ ‖x‖ ≤ r`, and square lifting.
* `H2`: **Integer-Radius Extremal-Normalized Smooth Annular Square Peg Conjecture**: the uniform
  side-length bound restricted to integer radii `m ≥ 2` and smooth annular curves whose
  maximal-norm point lies on the positive `x`-axis `!₂[r, 0]`.
-/

namespace OMA.R_InscribedSquare_inscribed_square_problem_R2_H3_R1

open Manifold
open scoped ContDiff EuclideanGeometry

/-- `SO(2)`-rotation normalization of a smooth annular Jordan curve so that its maximal-norm
point lies at `!₂[r, 0]` (`1 ≤ r ≤ R`) while preserving inscribed squares and side lengths. -/
def H1 : Prop :=
  ∀ (R : ℝ) (α : Circle → ℝ²) (V : Set ℝ²), 1 < R →
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ α →
    IsOpen V → Bornology.IsBounded V → IsConnected V →
    frontier V = Set.range α →
    Metric.ball (0 : ℝ²) 1 ⊆ V → V ⊆ Metric.ball (0 : ℝ²) R →
    ∃ (α' : Circle → ℝ²) (V' : Set ℝ²) (r : ℝ),
      IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ α' ∧
      IsOpen V' ∧ Bornology.IsBounded V' ∧ IsConnected V' ∧
      frontier V' = Set.range α' ∧
      Metric.ball (0 : ℝ²) 1 ⊆ V' ∧ V' ⊆ Metric.ball (0 : ℝ²) R ∧
      1 ≤ r ∧ r ≤ R ∧ !₂[r, 0] ∈ Set.range α' ∧
      (∀ x ∈ Set.range α', 1 ≤ ‖x‖ ∧ ‖x‖ ≤ r) ∧
      ∀ a' b' : ℝ²,
        a' ∈ Set.range α' → a' + b' ∈ Set.range α' →
        a' + b' + !₂[-b' 1, b' 0] ∈ Set.range α' →
        a' + !₂[-b' 1, b' 0] ∈ Set.range α' →
        ∃ a b : ℝ², ‖b‖ = ‖b'‖ ∧
          a ∈ Set.range α ∧ a + b ∈ Set.range α ∧
          a + b + !₂[-b 1, b 0] ∈ Set.range α ∧
          a + !₂[-b 1, b 0] ∈ Set.range α

/-- Smooth annular quantitative square peg conjecture for integer outer radii `m ≥ 2` and curves
normalized to attain their maximum norm on the positive `x`-axis at `!₂[r, 0]`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ∃ c : ℝ, 0 < c ∧
      ∀ (α : Circle → ℝ²) (V : Set ℝ²) (r : ℝ),
        IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ α →
        IsOpen V → Bornology.IsBounded V → IsConnected V →
        frontier V = Set.range α →
        Metric.ball (0 : ℝ²) 1 ⊆ V → V ⊆ Metric.ball (0 : ℝ²) (m : ℝ) →
        1 ≤ r → r ≤ (m : ℝ) → !₂[r, 0] ∈ Set.range α →
        (∀ x ∈ Set.range α, 1 ≤ ‖x‖ ∧ ‖x‖ ≤ r) →
        ∃ a b : ℝ²,
          c ≤ ‖b‖ ∧
          a ∈ Set.range α ∧ a + b ∈ Set.range α ∧
          a + b + !₂[-b 1, b 0] ∈ Set.range α ∧
          a + !₂[-b 1, b 0] ∈ Set.range α

theorem main : H1 → H2 → OMA.R_InscribedSquare_inscribed_square_problem_R2.H3 := by
  intro h1 h2 R hR
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt R
  let m : ℕ := max m₀ 2
  have hm2 : 2 ≤ m := le_max_right m₀ 2
  have hRm : R ≤ (m : ℝ) := le_trans hm₀.le (by exact_mod_cast le_max_left m₀ 2)
  have hm_gt : (1 : ℝ) < (m : ℝ) := lt_of_lt_of_le hR hRm
  obtain ⟨c, hc, hsq⟩ := h2 m hm2
  refine ⟨c, hc, fun α V hsm hopen hbdd hconn hfront hin hout => ?_⟩
  have hout' : V ⊆ Metric.ball (0 : ℝ²) (m : ℝ) := hout.trans (Metric.ball_subset_ball hRm)
  obtain ⟨α', V', r, hsm', hopen', hbdd', hconn', hfront', hin', hout'', hr1, hrm, hrmem, hrbnd,
    hlift⟩ := h1 (m : ℝ) α V hm_gt hsm hopen hbdd hconn hfront hin hout'
  obtain ⟨a', b', hb', ha0, ha1, ha2, ha3⟩ :=
    hsq α' V' r hsm' hopen' hbdd' hconn' hfront' hin' hout'' hr1 hrm hrmem hrbnd
  obtain ⟨a, b, hbeq, h0, h1', h2', h3'⟩ := hlift a' b' ha0 ha1 ha2 ha3
  exact ⟨a, b, by rw [hbeq]; exact hb', h0, h1', h2', h3'⟩

end OMA.R_InscribedSquare_inscribed_square_problem_R2_H3_R1
