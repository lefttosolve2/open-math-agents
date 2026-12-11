import OMAReductions.R_oeis_a339929_R1_H2_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a339929…H2.R1.H2.R1.H2.R1`: split the two `k`-dependent inequalities

`H2` of that reduction is the parameterised two-sided growth bound: for every `k ≥ 2` there is a threshold `B` past
which consecutive values of `a` differ by at most a factor of `(k+1)/k` in either direction:

    ∀ k, 2 ≤ k → ∃ B, ∀ n, B ≤ a n → B ≤ a (n+1) →
      k * a (n+1) ≤ (k+1) * a n  ∧  k * a n ≤ (k+1) * a (n+1)

The conclusion is a **conjunction of two inequalities**, so it splits into the two directions:

* `H1` — the **upward** bound `k * a (n+1) ≤ (k+1) * a n`;
* `H2` — the **downward** bound `k * a n ≤ (k+1) * a (n+1)`.

They are independent: each bounds the ratio in one direction, and a sequence can violate either alone.

**Glue note.** The split combines an existential constant (`∃ B`), sound by round 594's refined rule: `B` appears in
the hypotheses as a **lower** bound (`B ≤ a n`), so increasing `B` strengthens them and `B = max B₁ B₂` serves both
branches. Note `k` is a *parameter* bound outside the existential, so the same `k` is passed to both branches and no
parameter combination is needed — only the threshold.
-/

-- Reduction oeis-a339929.R1.H2.R1.H2.R1.H2.R1 of step oeis-a339929.R1.H2.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a339929_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a339929

/-- The upward bound for parameter `k`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ B : ℕ, ∀ n : ℕ, B ≤ a n → B ≤ a (n + 1) →
    k * a (n + 1) ≤ (k + 1) * a n

/-- The downward bound for parameter `k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ B : ℕ, ∀ n : ℕ, B ≤ a n → B ≤ a (n + 1) →
    k * a n ≤ (k + 1) * a (n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a339929_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨B1, hB1⟩ := h1 k hk
  obtain ⟨B2, hB2⟩ := h2 k hk
  refine ⟨max B1 B2, fun n hn1 hn2 => ?_⟩
  exact ⟨hB1 n (le_trans (le_max_left _ _) hn1) (le_trans (le_max_left _ _) hn2),
         hB2 n (le_trans (le_max_right _ _) hn1) (le_trans (le_max_right _ _) hn2)⟩

end OMA.R_oeis_a339929_R1_H2_R1_H2_R1_H2_R1
