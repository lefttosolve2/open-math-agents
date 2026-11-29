import Mathlib

/-!
# Eventual vanishing of a sequence dominated by its tails

Source: https://mathoverflow.net/questions/284481
Credit: @marcusbuffett

Question (MathOverflow 284481, 2017). A paper asserts without proof the following statement,
and the asker asks for a proof. Let `(F_N)` and `(G_N)` be sequences of complex numbers with

* (i) `lim_{N → ∞} |F_N|^{1/N} = 0`;
* (ii) `limsup_{N → ∞} |G_N|^{1/N} ≤ 1`;
* (iii) there are `N₀ ∈ ℕ` and `C > 0` with `|F_N| ≤ C |G_N| ∑_{k = N+1}^∞ |F_k|` for all `N ≥ N₀`.

Then there is `N₁` such that `F_N = 0` for all `N ≥ N₁`.

`main` states that this assertion is false.

Conventions:
* `|x|^{1/N}` is the real power `‖x‖ ^ (1 / (N : ℝ))`.
* Condition (ii) is written in its elementary form: for every `ε > 0`, eventually
  `|G_N|^{1/N} ≤ 1 + ε`.
* The tail `∑_{k = N+1}^∞ |F_k|` is `∑' k : ℕ, ‖F (N + 1 + k)‖`. Condition (i) already makes this
  series converge, so Lean's convention for non-summable `tsum` plays no role.
-/

open Filter Topology

namespace OMA.S_mo_284481

/-- The statement asserted in the paper (sequences satisfying (i), (ii), (iii) are eventually
zero) is false. -/
theorem main :
    ¬ ∀ F G : ℕ → ℂ,
      Tendsto (fun N : ℕ => ‖F N‖ ^ (1 / (N : ℝ))) atTop (𝓝 0) →
      (∀ ε > 0, ∀ᶠ N in atTop, ‖G N‖ ^ (1 / (N : ℝ)) ≤ 1 + ε) →
      (∃ N₀ : ℕ, ∃ C > (0 : ℝ), ∀ N ≥ N₀, ‖F N‖ ≤ C * ‖G N‖ * ∑' k : ℕ, ‖F (N + 1 + k)‖) →
      ∃ N₁ : ℕ, ∀ N ≥ N₁, F N = 0 := by
  sorry

end OMA.S_mo_284481
