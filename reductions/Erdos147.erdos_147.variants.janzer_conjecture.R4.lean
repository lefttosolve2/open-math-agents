import FormalConjectures.ErdosProblems.«147»

-- Reduction Erdos147.erdos_147.variants.janzer_conjecture.R4 of Erdős Problem 147 (Janzer conjecture)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Rational-Slack & `Copy`-Free Edge-Bound Reduction of Janzer's Conjecture (Erdős #147)

Eliminates `=O[atTop]`, `SimpleGraph.extremalNumber`, and arbitrary real `ε > 0` from
`Erdos147.erdos_147.variants.janzer_conjecture`:
1. `H1`: **Rational-Slack `extremalNumber` & Regularity-Order Bridge** —
   (a) Any nonempty `r`-regular graph `H : SimpleGraph (Fin q)` satisfies `r + 1 ≤ q`.
   (b) If `k ≥ 1`, `1 / (k : ℝ) ≤ ε`, and every `H`-free graph `G : SimpleGraph (Fin n)` with
       `n ≥ N₀` satisfies `(G.edgeFinset.card : ℝ) ≤ C * n ^ (2 - 2 / r + 1 / k)`, then
       `(fun n => (extremalNumber n H : ℝ)) =O[atTop] (fun n => n ^ (2 - 2 / r + ε))`.
2. `H2`: **Rational-Slack `H`-Free Edge-Bound Core** — for every `r ≥ 3` and `k ≥ 1`,
   existence of `q ≥ r + 1`, an `r`-regular `H : SimpleGraph (Fin q)`, `C > 0`, and `N₀`
   such that every `H`-free `G : SimpleGraph (Fin n)` (`n ≥ N₀`) has
   `(G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ (2 - 2 / (r : ℝ) + 1 / (k : ℝ))`.
-/

namespace OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R4

open Filter Asymptotics SimpleGraph
open scoped Classical

/-- Rational-slack `=O[atTop]` bridge for `extremalNumber` plus the `r + 1 ≤ q` bound for
nonempty `r`-regular graphs. -/
def H1 : Prop :=
  (∀ (q r : ℕ) (H : SimpleGraph (Fin q)), 0 < q → H.IsRegularOfDegree r → r + 1 ≤ q) ∧
  (∀ (q r k N₀ : ℕ) (H : SimpleGraph (Fin q)) (C ε : ℝ),
    0 < k → 0 ≤ C → 1 / (k : ℝ) ≤ ε →
    (∀ n ≥ N₀, ∀ G : SimpleGraph (Fin n), H.Free G →
      (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ (2 - 2 / (r : ℝ) + 1 / (k : ℝ))) →
    (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (2 - 2 / (r : ℝ) + ε))

/-- Rational-slack explicit `H`-free edge-bound core. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ k : ℕ, 1 ≤ k →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), r + 1 ≤ q ∧ H.IsRegularOfDegree r ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ,
        ∀ n ≥ N₀, ∀ G : SimpleGraph (Fin n), H.Free G →
          (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ (2 - 2 / (r : ℝ) + 1 / (k : ℝ))

theorem main : H1 → H2 → type_of% @Erdos147.erdos_147.variants.janzer_conjecture := by
  rintro ⟨_, hbridge⟩ hcore r hr ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨q, H, hq, hreg, C, hC, N₀, hbd⟩ := hcore r hr (k + 1) (by omega)
  refine ⟨q, H, by omega, hreg, ?_⟩
  have hle : 1 / ((k + 1 : ℕ) : ℝ) ≤ ε := by
    push_cast
    exact le_of_lt hk
  exact hbridge q r (k + 1) N₀ H C ε (by omega) hC hle hbd

end OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R4
