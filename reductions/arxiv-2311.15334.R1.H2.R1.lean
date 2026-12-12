import OMAReductions.R_arxiv_2311_15334_R1
import Mathlib

/-!
# Reverse caterpillar pruning and a residual branching vertex

Source: https://arxiv.org/abs/2311.15334
Credit: @tyagishubham177

Use the two counts at a root from R1. The two elementary moves
(a,b) to (a+b,a) and (2a,b) have disjoint images for a > b > 0.
They produce caterpillars. All other trees have a vertex incident
to at least three branches of size at least two. The four pairs in
H2 describe the remainder at that vertex and three such branches.

Quantifying over predicates closed under the R1 operations lets us
use the least such predicate without naming a private declaration.
-/

namespace OMA.R_arxiv_2311_15334_R1_H2_R1

/-- Soundness of the deterministic reverse test. -/
def H1 : Prop :=
  let D := fun w : ℕ × ℕ =>
    if w.2 < w.1 ∧ w.1 < 2 * w.2 then (w.2, w.1 - w.2)
    else if 2 * w.2 < w.1 ∧ w.1 % 2 = 0 then (w.1 / 2, w.2)
    else w
  ∀ P : ℕ → ℕ → Prop, P 1 1 →
    (∀ a b c d, P a b → P c d → P (a * (c + d)) (b * c)) →
    ∀ (w : ℕ × ℕ) (n : ℕ), D^[n] w = (2, 1) → P w.1 w.2

/-- Only sums missed by the test need a genuine three-arm decomposition. -/
def H2 : Prop :=
  let D := fun w : ℕ × ℕ =>
    if w.2 < w.1 ∧ w.1 < 2 * w.2 then (w.2, w.1 - w.2)
    else if 2 * w.2 < w.1 ∧ w.1 % 2 = 0 then (w.1 / 2, w.2)
    else w
  ∃ N : ℕ, ∀ m : ℕ, N < m →
    (∀ w : ℕ × ℕ, w.1 + w.2 = m → ∀ n : ℕ, D^[n] w ≠ (2, 1)) →
    ∀ P : ℕ → ℕ → Prop, P 1 1 →
      (∀ a b c d, P a b → P c d → P (a * (c + d)) (b * c)) →
      ∃ a b c d e f g h : ℕ, P a b ∧ P c d ∧ P e f ∧ P g h ∧
        2 ≤ c ∧ 2 ≤ e ∧ 2 ≤ g ∧
        m = a * (c + d) * (e + f) * (g + h) + b * c * e * g

lemma cover (test : H1) (branching : H2) :
    ∃ N : ℕ, ∀ m : ℕ, N < m →
      ∀ P : ℕ → ℕ → Prop, P 1 1 →
        (∀ a b c d, P a b → P c d → P (a * (c + d)) (b * c)) →
        ∃ a b : ℕ, P a b ∧ a + b = m := by
  obtain ⟨N, hN⟩ := branching
  refine ⟨N, ?_⟩
  intro m hm P init join
  let D := fun w : ℕ × ℕ =>
    if w.2 < w.1 ∧ w.1 < 2 * w.2 then (w.2, w.1 - w.2)
    else if 2 * w.2 < w.1 ∧ w.1 % 2 = 0 then (w.1 / 2, w.2)
    else w
  by_cases hit : ∃ w : ℕ × ℕ, w.1 + w.2 = m ∧ ∃ n : ℕ, D^[n] w = (2, 1)
  · obtain ⟨w, hs, n, hn⟩ := hit
    exact ⟨w.1, w.2, test P init join w n hn, hs⟩
  · obtain ⟨a, b, c, d, e, f, g, h, hab, hcd, hef, hgh, _, _, _, eq⟩ :=
      hN m hm (fun w hs n hn => hit ⟨w, hs, n, hn⟩) P init join
    have h₁ := join a b c d hab hcd
    have h₂ := join _ _ e f h₁ hef
    exact ⟨_, _, join _ _ g h h₂ hgh, eq.symm⟩

theorem main : H1 → H2 → OMA.R_arxiv_2311_15334_R1.H2 := by
  intro test branching
  obtain ⟨N, hN⟩ := cover test branching
  refine ⟨N, ?_⟩
  intro m hm
  refine hN m hm _ ?_ ?_
  · constructor
  · intro a b c d hab hcd
    constructor <;> assumption

end OMA.R_arxiv_2311_15334_R1_H2_R1
