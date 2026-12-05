import FormalConjectures.ErdosProblems.«86»

-- Reduction Erdos86.erdos_86.R5 of Erdős Problem 86
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Canonical-Edge & 2-Face Classification Reduction of Erdős Problem 86

Every edge `{u, v}` of the hypercube `Q_n = SimpleGraph.hypercube n` flips a unique coordinate
`i : Fin n`, with `u i = false` at exactly one endpoint; and every 4-cycle in `Q_n` is literally
a 2-dimensional subcube (a 2-face `{u, u ⊕ e_i, u ⊕ e_i ⊕ e_j, u ⊕ e_j}`).

This splits Erdős Problem 86 into two exact, lossless steps:
1. `H1`: **Canonical-Edge Count & 2-Face Classification Bridge** — for every `n : ℕ` and
   `H ≤ hypercube n`, the canonical directed-edge set
   `E(H) = {(u, i) | u i = false ∧ H.Adj u (Function.update u i true)}` has cardinality exactly
   `H.edgeSet.ncard`, and `cycleGraph 4 ⊑ H` holds if and only if `E(H)` contains all four
   canonical edges of some 2-face `(u, i, j)` (`i ≠ j`, `u i = false`, `u j = false`).
2. `H2`: **Pure Boolean-Cube 2-Face Turán Core** — eliminates `SimpleGraph`, `hypercube`,
   `cycleGraph`, `Copy`, `edgeSet.ncard`, and `ℝ` completely: for every `k ≥ 1`, eventually
   every `E : Finset ((Fin n → Bool) × Fin n)` of `false`-anchored edges with
   `(k + 2) * n * 2 ^ (n - 1) ≤ 2 * k * E.card` contains a full 2-face.
-/

namespace OMA.R_Erdos86_erdos_86_R5

open Filter SimpleGraph Finset
open scoped Classical

/-- Canonical-edge count and 2-face classification bridge for subgraphs of `Q_n`: `H.edgeSet.ncard`
equals the number of `false`-anchored edges `(u, i)`, and `cycleGraph 4 ⊑ H` is equivalent to the
existence of a full 2-face `(u, i, j)`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n → Bool)), H ≤ hypercube n →
    let E := Finset.univ.filter (fun p : (Fin n → Bool) × Fin n =>
      p.1 p.2 = false ∧ H.Adj p.1 (Function.update p.1 p.2 true))
    H.edgeSet.ncard = E.card ∧
    (cycleGraph 4 ⊑ H ↔
      ∃ (u : Fin n → Bool) (i j : Fin n), i ≠ j ∧ u i = false ∧ u j = false ∧
        (u, i) ∈ E ∧ (u, j) ∈ E ∧
        (Function.update u i true, j) ∈ E ∧ (Function.update u j true, i) ∈ E)

/-- Pure Boolean-cube 2-face Turán core: for every `k ≥ 1`, for all sufficiently large `n`,
any set `E` of `false`-anchored edges in `Q_n` with `(k + 2) * n * 2 ^ (n - 1) ≤ 2 * k * E.card`
contains all four canonical edges of some 2-face. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N, ∀ E : Finset ((Fin n → Bool) × Fin n),
    (∀ p ∈ E, p.1 p.2 = false) →
    (k + 2) * n * 2 ^ (n - 1) ≤ 2 * k * E.card →
    ∃ (u : Fin n → Bool) (i j : Fin n), i ≠ j ∧ u i = false ∧ u j = false ∧
      (u, i) ∈ E ∧ (u, j) ∈ E ∧
      (Function.update u i true, j) ∈ E ∧ (Function.update u j true, i) ∈ E

theorem main : H1 → H2 → type_of% @Erdos86.erdos_86 := by
  intro h1 h2 ε hε
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / ε)
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have hpos : (0 : ℝ) < 1 / ε := div_pos one_pos hε
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinv_le : (1 : ℝ) / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hk_pos]
    have h1' : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_gt
    linarith [mul_comm (k : ℝ) ε]
  obtain ⟨N, hN⟩ := h2 k hk1
  filter_upwards [eventually_ge_atTop N] with n hn H hH hcard
  have ⟨hcount, hiff⟩ := h1 n H hH
  set E := Finset.univ.filter (fun p : (Fin n → Bool) × Fin n =>
    p.1 p.2 = false ∧ H.Adj p.1 (Function.update p.1 p.2 true))
  have hE_anchor : ∀ p ∈ E, p.1 p.2 = false := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hE_card : (k + 2) * n * 2 ^ (n - 1) ≤ 2 * k * E.card := by
    have hreal : ((k + 2 : ℕ) : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) ≤
        (2 * k : ℕ) * (E.card : ℝ) := by
      have hhalf : (1 / 2 + 1 / (k : ℝ)) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) ≤ (E.card : ℝ) := by
        rw [← hcount]
        have hstep : (1 / 2 + 1 / (k : ℝ)) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) ≤
            (1 / 2 + ε) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) := by
          gcongr
        exact hstep.trans hcard
      have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
      have hcoef : (2 * (k : ℝ)) * (1 / 2 + 1 / (k : ℝ)) = ((k + 2 : ℕ) : ℝ) := by
        push_cast
        field_simp [hk_pos.ne']
      calc
        ((k + 2 : ℕ) : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ)
            = (2 * (k : ℝ)) * ((1 / 2 + 1 / (k : ℝ)) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ)) := by
              rw [← hcoef]; ring
        _ ≤ (2 * (k : ℝ)) * (E.card : ℝ) := hmul
        _ = ((2 * k : ℕ) : ℝ) * (E.card : ℝ) := by push_cast; ring
    exact_mod_cast hreal
  exact hiff.mpr (hN n hn E hE_anchor hE_card)

end OMA.R_Erdos86_erdos_86_R5
