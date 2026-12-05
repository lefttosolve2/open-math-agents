import FormalConjectures.ErdosProblems.«161»

-- Reduction Erdos161.erdos_161.parts.ii.R5 of Erdős Problem 161 (part ii)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Monotone Symmetric-Window Reduction of Erdős Problem 161 (part ii)

Uses the exact monotonicity of `Hypergraph.balancedColoringThreshold n t α` in `α ∈ ℝ` (proved
unconditionally in `H1`, together with the trivial upper bound `≤ n + 1`) to collapse both
arbitrary real density parameters `α, β ∈ (0, 1/2)` and the two-sided `=Θ[atTop]` comparison
into a single `ℕ`-indexed one-sided jump inequality:

1. `H1`: **Monotonicity & Trivial Upper Bound of `balancedColoringThreshold`** — for all `n, t`
   and `α ≤ β`, `balancedColoringThreshold n t α ≤ n + 1` and
   `balancedColoringThreshold n t α ≤ balancedColoringThreshold n t β`.
2. `H2`: **Single-Parameter Symmetric-Window Jump Core** — for every `t ≥ 3` and `k ≥ 3`,
   there exist `C, N : ℕ` such that for all `n ≥ N`,
   `balancedColoringThreshold n t (1 / 2 - 1 / k) ≤ C * balancedColoringThreshold n t (1 / k)`.

`main` sandwiches any `α, β ∈ (0, 1/2)` inside `[1/k, 1/2 - 1/k]` for a single `k ≥ 3` and
derives `=Θ[atTop]` in both directions from `H1` and `H2`.
-/

namespace OMA.R_Erdos161_erdos_161_parts_ii_R5

open Filter Asymptotics

/-- Monotonicity and trivial upper bound for `Hypergraph.balancedColoringThreshold`. -/
def H1 : Prop :=
  (∀ n t : ℕ, ∀ α : ℝ, Hypergraph.balancedColoringThreshold n t α ≤ n + 1) ∧
  (∀ n t : ℕ, ∀ α β : ℝ, α ≤ β →
    Hypergraph.balancedColoringThreshold n t α ≤ Hypergraph.balancedColoringThreshold n t β)

/-- Single-parameter symmetric-window jump core: for every `t ≥ 3` and `k ≥ 3`,
`F^{(t)}(n, 1/2 - 1/k) ≤ C * F^{(t)}(n, 1/k)` for all sufficiently large `n`. -/
def H2 : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∀ k : ℕ, 3 ≤ k → ∃ C N : ℕ, ∀ n ≥ N,
    Hypergraph.balancedColoringThreshold n t (1 / 2 - 1 / (k : ℝ)) ≤
      C * Hypergraph.balancedColoringThreshold n t (1 / (k : ℝ))

theorem main : H1 → H2 → type_of% @Erdos161.erdos_161.parts.ii := by
  rintro ⟨_, hmono⟩ h2 t ht α β hα0 hαhalf hβ0 hβhalf
  let m : ℝ := min (min α β) (min (1 / 2 - α) (1 / 2 - β))
  have hm_pos : 0 < m := by
    dsimp only [m]
    exact lt_min (lt_min hα0 hβ0) (lt_min (by linarith) (by linarith))
  obtain ⟨k0, hk0⟩ := exists_nat_gt (1 / m)
  let k : ℕ := max k0 3
  have hk3 : 3 ≤ k := le_max_right _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinv_le_m : 1 / (k : ℝ) ≤ m := by
    rw [div_le_iff₀ hk_pos]
    have h1 : 1 < (k0 : ℝ) * m := by
      have := (div_lt_iff₀ hm_pos).mp hk0
      linarith
    have h2 : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k0 3
    nlinarith
  have hlo_α : 1 / (k : ℝ) ≤ α :=
    hinv_le_m.trans ((min_le_left _ _).trans (min_le_left α β))
  have hlo_β : 1 / (k : ℝ) ≤ β :=
    hinv_le_m.trans ((min_le_left _ _).trans (min_le_right α β))
  have hhi_α : α ≤ 1 / 2 - 1 / (k : ℝ) := by
    have h := hinv_le_m.trans ((min_le_right _ _).trans (min_le_left (1 / 2 - α) (1 / 2 - β)))
    linarith
  have hhi_β : β ≤ 1 / 2 - 1 / (k : ℝ) := by
    have h := hinv_le_m.trans ((min_le_right _ _).trans (min_le_right (1 / 2 - α) (1 / 2 - β)))
    linarith
  obtain ⟨C, N, hCN⟩ := h2 t ht k hk3
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(C : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hstep : Hypergraph.balancedColoringThreshold n t α ≤
        C * Hypergraph.balancedColoringThreshold n t β := by
      calc Hypergraph.balancedColoringThreshold n t α
          ≤ Hypergraph.balancedColoringThreshold n t (1 / 2 - 1 / (k : ℝ)) :=
            hmono n t α _ hhi_α
        _ ≤ C * Hypergraph.balancedColoringThreshold n t (1 / (k : ℝ)) := hCN n hn
        _ ≤ C * Hypergraph.balancedColoringThreshold n t β :=
            Nat.mul_le_mul_left C (hmono n t _ β hlo_β)
    exact_mod_cast hstep
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(C : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hstep : Hypergraph.balancedColoringThreshold n t β ≤
        C * Hypergraph.balancedColoringThreshold n t α := by
      calc Hypergraph.balancedColoringThreshold n t β
          ≤ Hypergraph.balancedColoringThreshold n t (1 / 2 - 1 / (k : ℝ)) :=
            hmono n t β _ hhi_β
        _ ≤ C * Hypergraph.balancedColoringThreshold n t (1 / (k : ℝ)) := hCN n hn
        _ ≤ C * Hypergraph.balancedColoringThreshold n t α :=
            Nat.mul_le_mul_left C (hmono n t _ α hlo_α)
    exact_mod_cast hstep

end OMA.R_Erdos161_erdos_161_parts_ii_R5
