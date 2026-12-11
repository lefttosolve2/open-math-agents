import FormalConjectures.ErdosProblems.«30»

-- Reduction Erdos30.erdos_30.variants.O_one.R5 of Erdős Problem 30 (O(1) variant)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-`ℕ` Perfect-Square Interpolation Reduction of Erdős Problem 30 (`O(1)` Variant)

Reduces the strong Erdős–Turán Sidon conjecture `h(N) = √N + O(1)` to pure-`ℕ` bounds at
perfect squares `N = m^2`:

1. `H1`: **Monotonicity & Perfect-Square `O(1)` Interpolation Bridge** — proves `Monotone Erdos30.h`
   and shows that if `h(m^2)` stays within `± C` of `m` for all `m ≥ M0`, then
   `|(h N : ℝ) - Real.sqrt N| ≤ C + 2` for all `N ≥ M0 ^ 2`.
2. `H2`: **Pure-`ℕ` Perfect-Square `h(m^2) = m ± C` Core** — eliminates `Real.sqrt`, `=O[atTop]`,
   and `ℝ` completely: `∃ C M0, ∀ m ≥ M0, Erdos30.h (m ^ 2) ≤ m + C ∧ m ≤ Erdos30.h (m ^ 2) + C`.
-/

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R5

open Filter

/-- Monotonicity of `Erdos30.h` and perfect-square interpolation: a uniform `± C` bound at
perfect squares `m ^ 2` implies `|(h N : ℝ) - √N| ≤ C + 2` for all `N ≥ M0 ^ 2`. -/
def H1 : Prop :=
  Monotone Erdos30.h ∧
  ∀ C M0 : ℕ, (∀ m ≥ M0, Erdos30.h (m ^ 2) ≤ m + C ∧ m ≤ Erdos30.h (m ^ 2) + C) →
    ∀ N ≥ M0 ^ 2, |(Erdos30.h N : ℝ) - Real.sqrt (N : ℝ)| ≤ ((C + 2 : ℕ) : ℝ)

/-- Pure-`ℕ` perfect-square Sidon `O(1)` core: there exist `C, M0 : ℕ` such that for all `m ≥ M0`,
`h(m ^ 2) ≤ m + C` and `m ≤ h(m ^ 2) + C`. -/
def H2 : Prop :=
  ∃ C M0 : ℕ, ∀ m ≥ M0, Erdos30.h (m ^ 2) ≤ m + C ∧ m ≤ Erdos30.h (m ^ 2) + C

theorem main : H1 → H2 → type_of% @Erdos30.erdos_30.variants.O_one := by
  rintro ⟨_, hinterp⟩ ⟨C, M0, hsq⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨((C + 2 : ℕ) : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop (M0 ^ 2)] with N hN
  rw [Real.norm_eq_abs, norm_one, mul_one]
  exact hinterp C M0 hsq N hN

end OMA.R_Erdos30_erdos_30_variants_O_one_R5
