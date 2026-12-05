import FormalConjectures.ErdosProblems.«41»
import Mathlib

/-!
# Cube-scale pure-`ℕ` and `B₃` volume-bound reduction for Erdős Problem 41

Reduces Erdős Problem 41 (`liminf |A ∩ [1, N]| / N^(1/3) = 0` for every infinite `B₃`
set `A ⊆ ℕ`) to a pure-`ℕ` cube-scale inequality with no `Real.rpow` or `liminf`,
and supplies the classical `B₃` triple-sum volume bound `|A ∩ [1, M]|³ ≤ 18 * M`:
- `H1`: Cube-scale `liminf` bridge and `B₃` volume bound — (i) every `B₃` set `A`
  satisfies `(A ∩ Set.Icc 1 M).ncard ^ 3 ≤ 18 * M` for all `M : ℕ` (by fiber-6
  counting of triple sums `a + b + c ∈ [3, 3M]`); and (ii) if for every `D ≥ 1` and
  `N₀` there exists `m ≥ N₀` with `D * (A ∩ Set.Icc 1 (m ^ 3)).ncard ≤ m`, then
  `Filter.atTop.liminf (fun N => (A ∩ Set.Icc 1 N).ncard / N^(1/3)) = 0`. (Provable.)
- `H2`: Open pure-`ℕ` cube-scale `B₃` core (receiving the volume bound for free).
-/

namespace OMA.R_Erdos41_erdos_41_R4

open Filter Set

/-- Classical `B₃` volume bound `|A ∩ [1, M]|³ ≤ 18 * M` and cube-scale `liminf = 0` bridge (provable). -/
def H1 : Prop :=
  (∀ A : Set ℕ, Erdos41.NtupleCondition A 3 → ∀ M : ℕ,
    (A ∩ Set.Icc 1 M).ncard ^ 3 ≤ 18 * M) ∧
  (∀ A : Set ℕ,
    (∀ M : ℕ, (A ∩ Set.Icc 1 M).ncard ^ 3 ≤ 18 * M) →
    (∀ D N₀ : ℕ, 1 ≤ D → ∃ m : ℕ, N₀ ≤ m ∧ D * (A ∩ Set.Icc 1 (m ^ 3)).ncard ≤ m) →
    Filter.atTop.liminf (fun N : ℕ => ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) = 0)

/-- Open pure-`ℕ` cube-scale `B₃` core: every infinite `B₃` set satisfying the volume bound
has `D * |A ∩ [1, m³]| ≤ m` infinitely often for every `D ≥ 1`. -/
def H2 : Prop :=
  ∀ A : Set ℕ, Erdos41.NtupleCondition A 3 → A.Infinite →
    (∀ M : ℕ, (A ∩ Set.Icc 1 M).ncard ^ 3 ≤ 18 * M) →
    ∀ D N₀ : ℕ, 1 ≤ D → ∃ m : ℕ, N₀ ≤ m ∧ D * (A ∩ Set.Icc 1 (m ^ 3)).ncard ≤ m

theorem main : H1 → H2 → type_of% @Erdos41.erdos_41 := by
  intro h1 h2 A htriple hinf
  obtain ⟨hvol, hbridge⟩ := h1
  have hAv := hvol A htriple
  exact hbridge A hAv (h2 A htriple hinf hAv)

end OMA.R_Erdos41_erdos_41_R4
