import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Szemeredi theorem in really dense sets

Source: https://mathoverflow.net/questions/446574
Credit: @gawydion

Given `δ > 0` and `k ≥ 3`, let `N_k(δ)` be the threshold such that for all `N' > N_k(δ)`,
every subset `A ⊆ ℤ / N'ℤ` with `|A| > δ N'` contains a nontrivial `k`-term arithmetic
progression `{x, x + d, ..., x + (k - 1)d}` with `d ≠ 0`. The question asks whether there
exists an absolute constant `C` such that `N_k(1 - 10 / k) ≤ k^(C + o(1))` for all large `k`.
-/

namespace OMA.S_mo_446574

/-- A subset `A ⊆ ℤ / Nℤ` contains a nontrivial `k`-term arithmetic progression. -/
def HasKTermAP (N k : ℕ) (A : Finset (ZMod N)) : Prop :=
  ∃ x d : ZMod N, d ≠ 0 ∧ ∀ i : Fin k, x + (i.val : ZMod N) * d ∈ A

theorem main :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 3 ≤ k →
        ∀ N : ℕ, 0 < N → (k : ℝ) ^ (C + ε) < (N : ℝ) →
          ∀ A : Finset (ZMod N),
            (1 - 10 / (k : ℝ)) * (N : ℝ) < (A.card : ℝ) →
            HasKTermAP N k A := by
  sorry

end OMA.S_mo_446574
