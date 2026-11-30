import OMAStatements.S_arxiv_2302_14043
import Mathlib

/-! With `u = x_{k+1} - x̂_k`, `v = x̂_k - x_*`, `w = x_k - x̂_k` we have
`x_{k+1} - x_* = u + v`, `x_k - x_* = w + v` and `u - w = -ω g_k(x̂_k)`, so expanding the two squares
gives the identity. The recursion for `x̂` follows by substituting
`x_{k+1} = x̂_{k+1} + γ g_k(x̂_k)` into the update rules. The two inequalities follow from
`ω L ≤ 1/4`, `μ ≤ L`, `ω ≥ 0` and `δ ≥ 0`. -/

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14043.main := by
  refine ⟨fun E _ _ g ω γ x xh h => ⟨fun k xs => ?_, fun k => ?_⟩, fun L μ δ ω hL hμ hδ hω0 hω => ?_⟩
  · obtain ⟨hc, -⟩ := h k
    set G := g k (xh k)
    have e1 : x (k + 1) - xs = (x (k + 1) - xh k) + (xh k - xs) := by abel
    have e2 : x k - xs = (x k - xh k) + (xh k - xs) := by abel
    have e3 : (x (k + 1) - xh k) - (x k - xh k) = -(ω • G) := by rw [hc]; abel
    have e4 : ⟪x (k + 1) - xh k, xh k - xs⟫ - ⟪x k - xh k, xh k - xs⟫ =
        -(ω * ⟪G, xh k - xs⟫) := by
      rw [← inner_sub_left, e3, inner_neg_left, real_inner_smul_left]
    rw [e1, e2, norm_add_sq_real, norm_add_sq_real, norm_sub_rev (xh k) (x k)]
    linarith
  · obtain ⟨h1, h2⟩ := h (k + 1)
    obtain ⟨-, h3⟩ := h k
    rw [h2, h1]
    have : x (k + 1) = xh (k + 1) + γ • g k (xh k) := by rw [h3]; abel
    rw [this, smul_sub]
    abel
  · have hωL : ω * L ≤ 1 / 4 := by
      rw [le_div_iff₀ (by positivity)] at hω
      nlinarith
    have hωμ : ω * μ ≤ ω * L := mul_le_mul_of_nonneg_left hμ hω0
    have hωL0 : 0 ≤ ω * L := mul_nonneg hω0 hL.le
    have hsq : (ω * L) ^ 2 ≤ 1 / 16 := by nlinarith
    have hδ' : 0 ≤ ω ^ 2 * δ := mul_nonneg (sq_nonneg ω) hδ
    constructor
    · nlinarith
    · nlinarith
