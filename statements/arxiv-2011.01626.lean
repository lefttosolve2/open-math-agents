import Mathlib

/-!
# An integral AM-GM inequality

Source: https://arxiv.org/abs/2011.01626, Proposition 5.6 (A. Nicholas Day, Victor Falgas-Ravry and
Andrew Treglown, "Extremal problems for multigraphs")

Let a and n be natural numbers, let t be an integer with 0 ≤ t ≤ n, and let w_1, ..., w_n be
non-negative integers whose sum is a n + t. Then

(i) the product of the w_i is at most a^(n-t) (a+1)^t;
(ii) if moreover t ≤ n - 2 and one of the w_i equals a - 1, then the product of the w_i is at most
(a-1) a^(n-t-2) (a+1)^(t+1).

Both parts of the proposition are stated. Modelling notes: the w_i are a function on `Fin n`. The
paper takes w_1 = a - 1 in part (ii); since both the hypothesis and the conclusion are symmetric in
the w_i, this is stated for an arbitrary index i, with the condition written as w_i + 1 = a to avoid
truncated subtraction (so a ≥ 1 there, and `a - 1` in the bound is the true difference). The condition
t ≤ n - 2 is written t + 2 ≤ n. The values a = 0 and n = 0 are allowed.
-/

namespace OMA.S_arxiv_2011_01626

theorem main : ∀ (a n t : ℕ), t ≤ n → ∀ w : Fin n → ℕ, ∑ i, w i = a * n + t →
    (∏ i, w i ≤ a ^ (n - t) * (a + 1) ^ t) ∧
    (t + 2 ≤ n → ∀ i, w i + 1 = a →
      ∏ j, w j ≤ (a - 1) * a ^ (n - t - 2) * (a + 1) ^ (t + 1)) := by
  sorry

end OMA.S_arxiv_2011_01626
