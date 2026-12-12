import OMAReductions.R_arxiv_2412_08399_R1
import Mathlib

/-!
# A single relative rank in three-dimensional Wythoff Nim

Credit: @tyagishubham177
Source: https://arxiv.org/abs/2412.08399

At the nth middle coordinate, count the third coordinates already
passed. Only the order of the two kinds of marks is needed, with
all first coordinates erased. The extremal slope inequalities
force rigidity at any possible limiting rank ratio.
-/

namespace OMA.R_arxiv_2412_08399_R1_H2_R1

open Filter Finset OMA.S_arxiv_2412_08399
open scoped Topology

/-- Algebraic rigidity for the lower and upper middle slopes. -/
def H1 : Prop :=
  ∀ r u w : ℝ, (0 < r ∧ r ≤ 1 ∧ 0 < 2*r-1 ∧ 1+r < u ∧ u ≤ w ∧
      3*r ≤ 2*(1-r)*u ∧
      r*w ≤ (2*r-1)*u*(w-1-r) ∧
      (2*r-1)*w*(u-1-r) ≤ r*u) →
    u = w ∧ r < 7/10

/-- Remaining frequency question on the two-letter order alone. -/
def H2 : Prop :=
  ∀ v : ℕ → Position, IsMexEnumeration v → ∃ r : ℝ,
    Tendsto (fun n : ℕ ↦
        (((Icc 1 n).filter fun i ↦ (v i).2.2 ≤ (v n).2.1).card : ℝ) / n)
        atTop (𝓝 r)

/-- The lower and upper slopes of the middle coordinate are bounded
using the partition of the coordinates, the almost equally spaced
triple, and the lower bound on the difference mex. -/
def H3 : Prop :=
  ∀ v : ℕ → Position, IsMexEnumeration v → ∀ r : ℝ,
    Tendsto (fun n : ℕ ↦
        (((Icc 1 n).filter fun i ↦ (v i).2.2 ≤ (v n).2.1).card : ℝ) / n)
        atTop (𝓝 r) →
    ∃ u w : ℝ, (0 < r ∧ r ≤ 1 ∧ 0 < 2*r-1 ∧ 1+r < u ∧ u ≤ w ∧
      3*r ≤ 2*(1-r)*u ∧
      r*w ≤ (2*r-1)*u*(w-1-r) ∧
      (2*r-1)*w*(u-1-r) ≤ r*u) ∧
      (u = w → Tendsto (fun n : ℕ ↦ ((v n).2.1 : ℝ) / n) atTop (𝓝 u))

/-- Invert the relative rank, then count the short and long differences. -/
def H4 : Prop :=
  ∀ v : ℕ → Position, IsMexEnumeration v → ∀ r u : ℝ, 0 < r → r < 7/10 →
    Tendsto (fun n : ℕ ↦
        (((Icc 1 n).filter fun i ↦ (v i).2.2 ≤ (v n).2.1).card : ℝ) / n)
        atTop (𝓝 r) →
    Tendsto (fun n : ℕ ↦ ((v n).2.1 : ℝ) / n) atTop (𝓝 u) →
    Tendsto (fun n : ℕ ↦
      (((Icc 1 n).filter fun i ↦ (v i).2.2 - (v i).2.1 < (v i).2.1 - (v i).1).card : ℝ) / n)
      atTop (𝓝 (u/r - u - 3/2))

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2412_08399_R1.H2 := by
  intro rigid ranks bounds recover v hv
  obtain ⟨r, hr⟩ := ranks v hv
  obtain ⟨u, w, h, conv⟩ := bounds v hv r hr
  obtain ⟨eq, cap⟩ := rigid r u w h
  exact ⟨u/r - u - 3/2, recover v hv r u h.1 cap hr (conv eq)⟩

end OMA.R_arxiv_2412_08399_R1_H2_R1
