import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R3
import Mathlib

/-!
# Step `Erdos142…H2.R3.H2.R1`: split the residue disjunction

`H2` of that reduction bounds, for every `k ≥ 3` with `k % 5 ∈ {3, 4}`, the count of three-term-ish
configurations in a finite set `A ⊆ [1,N]` free of `k`-term APs, by `N² / exp((log log N)^20)` eventually in
`N`.

The hypothesis `k % 5 = 3 ∨ k % 5 = 4` is a **disjunction of two residue classes**, and
`(A ∨ B) → P` is logically equivalent to `(A → P) ∧ (B → P)`, so the split is exact:

* `H1` — the class `k ≡ 3 (mod 5)`;
* `H2` — the class `k ≡ 4 (mod 5)`.

Both classes are inhabited above the threshold (`k = 3` and `k = 4`), and they are disjoint, so the split loses
nothing. The residue classes matter because the AP-free hypothesis is applied to a length `k` that sits in a
different congruence class mod 5; the counting/norm argument can be tuned per class rather than uniformly.
`main` supplies the case by `rcases` on the disjunction.
-/

-- Reduction Erdos142.erdos_142.variants.lower.R51.H2.R3.H2.R1 of step
-- Erdos142.erdos_142.variants.lower.R51.H2.R3.H2
-- Credit: @thread3d

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1

open Erdos142 Filter Real

/-- The class `k ≡ 3 (mod 5)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 5 = 3 → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k →
      (((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card : ℝ) ≤
        (N : ℝ) ^ 2 / exp ((log (log (N : ℝ))) ^ 20)

/-- The class `k ≡ 4 (mod 5)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 5 = 4 → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k →
      (((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card : ℝ) ≤
        (N : ℝ) ^ 2 / exp ((log (log (N : ℝ))) ^ 20)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3.H2 := by
  intro h1 h2 k hk hres
  rcases hres with h3 | h4
  · exact h1 k hk h3
  · exact h2 k hk h4

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1
