import FormalConjectures.ErdosProblems.«500»

-- Reduction Erdos500.erdos_500.variants.turan_conjecture.R4 of Erdős Problem 500 (Turán conjecture)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-`ℕ` Two-Sided Turán Lower/Upper Ratio Reduction of Erdős Problem 500 (Turán Conjecture)

Splits Turán's tetrahedron conjecture
`(fun n ↦ (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ)) ~[atTop] (fun n ↦ 5 / 9 * (n.choose 3 : ℝ))`
into two pure-`ℕ` asymptotic ratio bounds:

1. `H1`: **Turán's Balanced 3-Partite Lower Bound** — for every `k ≥ 1`, eventually
   `(5 * k - 9) * n.choose 3 ≤ 9 * k * Hypergraph.cliqueExtremalNumber n 3 4` (proved in
   `R4.H1` by explicit construction of Turán's cyclic 3-partite `K_4^3`-free 3-graph on `Fin n`).
2. `H2`: **Pure-`ℕ` Tetrahedron Turán Upper Bound** — for every `k ≥ 1`, eventually
   `9 * k * Hypergraph.cliqueExtremalNumber n 3 4 ≤ (5 * k + 9) * n.choose 3`.

`main` assembles `Asymptotics.IsEquivalent` (`~[atTop]`) directly from `H1` and `H2`.
-/

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R4

open Filter Asymptotics

/-- Turán's balanced 3-partite lower bound in pure-`ℕ` form: for every `k ≥ 1`, eventually
`(5 * k - 9) * n.choose 3 ≤ 9 * k * ex_3(n, K_4^3)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N,
    (5 * k - 9) * n.choose 3 ≤ 9 * k * Hypergraph.cliqueExtremalNumber n 3 4

/-- Open tetrahedron Turán upper bound in pure-`ℕ` form: for every `k ≥ 1`, eventually
`9 * k * ex_3(n, K_4^3) ≤ (5 * k + 9) * n.choose 3`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N,
    9 * k * Hypergraph.cliqueExtremalNumber n 3 4 ≤ (5 * k + 9) * n.choose 3

theorem main : H1 → H2 → type_of% @Erdos500.erdos_500.variants.turan_conjecture := by
  intro h1 h2
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨k0, hk0⟩ := exists_nat_gt (9 / (5 * c))
  let k : ℕ := max k0 2
  have hk2 : 2 ≤ k := le_max_right _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1_le_k : 1 ≤ k := by omega
  have hinv_le : (1 : ℝ) / (k : ℝ) ≤ (5 / 9 : ℝ) * c := by
    have hgt : 9 / (5 * c) < (k : ℝ) := lt_of_lt_of_le hk0 (by exact_mod_cast le_max_left k0 2)
    have h9 : 9 < (k : ℝ) * (5 * c) := (div_lt_iff₀ (by positivity)).mp hgt
    rw [div_le_iff₀ hk_pos]
    linarith
  obtain ⟨N1, hN1⟩ := h1 k h1_le_k
  obtain ⟨N2, hN2⟩ := h2 k h1_le_k
  filter_upwards [eventually_ge_atTop (max N1 N2)] with n hn
  have hlo : (5 * k - 9) * n.choose 3 ≤ 9 * k * Hypergraph.cliqueExtremalNumber n 3 4 :=
    hN1 n ((le_max_left _ _).trans hn)
  have hhi : 9 * k * Hypergraph.cliqueExtremalNumber n 3 4 ≤ (5 * k + 9) * n.choose 3 :=
    hN2 n ((le_max_right _ _).trans hn)
  have h5k9 : 9 ≤ 5 * k := by omega
  have hloR : (5 * (k : ℝ) - 9) * (n.choose 3 : ℝ) ≤
      9 * (k : ℝ) * (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) := by
    have hcast : ((5 * k - 9 : ℕ) : ℝ) * (n.choose 3 : ℝ) ≤
        ((9 * k : ℕ) : ℝ) * (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) := by exact_mod_cast hlo
    rw [Nat.cast_sub h5k9] at hcast
    push_cast at hcast
    exact hcast
  have hhiR : 9 * (k : ℝ) * (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) ≤
      (5 * (k : ℝ) + 9) * (n.choose 3 : ℝ) := by
    have hcast : ((9 * k : ℕ) : ℝ) * (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) ≤
        ((5 * k + 9 : ℕ) : ℝ) * (n.choose 3 : ℝ) := by exact_mod_cast hhi
    push_cast at hcast
    exact hcast
  have hdiv_lo : (5 / 9 - 1 / (k : ℝ)) * (n.choose 3 : ℝ) ≤
      (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) := by
    have h9k : (0 : ℝ) < 9 * (k : ℝ) := by positivity
    rw [← mul_le_mul_iff_right₀ h9k]
    have hcoef : (5 / 9 - 1 / (k : ℝ)) * (n.choose 3 : ℝ) * (9 * (k : ℝ)) =
        (5 * (k : ℝ) - 9) * (n.choose 3 : ℝ) := by field_simp [hk_pos.ne']
    linarith
  have hdiv_hi : (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) ≤
      (5 / 9 + 1 / (k : ℝ)) * (n.choose 3 : ℝ) := by
    have h9k : (0 : ℝ) < 9 * (k : ℝ) := by positivity
    rw [← mul_le_mul_iff_right₀ h9k]
    have hcoef : (5 / 9 + 1 / (k : ℝ)) * (n.choose 3 : ℝ) * (9 * (k : ℝ)) =
        (5 * (k : ℝ) + 9) * (n.choose 3 : ℝ) := by field_simp [hk_pos.ne']
    linarith
  have habs : |(Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) - 5 / 9 * (n.choose 3 : ℝ)| ≤
      (1 / (k : ℝ)) * (n.choose 3 : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ (5 / 9 : ℝ) * (n.choose 3 : ℝ))]
  calc |(Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) - 5 / 9 * (n.choose 3 : ℝ)|
      ≤ (1 / (k : ℝ)) * (n.choose 3 : ℝ) := habs
    _ ≤ ((5 / 9 : ℝ) * c) * (n.choose 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hinv_le (Nat.cast_nonneg _)
    _ = c * (5 / 9 * (n.choose 3 : ℝ)) := by ring

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R4
