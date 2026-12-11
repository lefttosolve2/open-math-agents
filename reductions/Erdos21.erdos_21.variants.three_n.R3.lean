import FormalConjectures.ErdosProblems.«21»

-- Reduction Erdos21.erdos_21.variants.three_n.R3 of Erdős Problem 21 (3n + O(1) conjecture)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Upper/Lower `sInf`-Elimination & Small-Value Reduction of Erdős Problem 21 (`3n + O(1)`)

Splits the Erdős–Lovász / Kahn conjecture `f(n) = 3n + O(1)` into three clean, independent steps:

1. `H1`: **Small-Value Certification (`f 1 = 1 ∧ f 2 = 3`) & `sInf`-Elimination Bridge** —
   proves the exact base values `Erdos21.f 1 = 1` and `Erdos21.f 2 = 3`, and translates upper
   and lower bounds on `Erdos21.f n` directly into witness-family and universal-family inequalities
   without `sInf`.
2. `H2`: **Upper Construction Core (`f n ≤ 3n + C₁`)** — eventually there exists an Erdős–Lovász
   family of order `n` of size at most `3 * n + C₁`.
3. `H3`: **Lower Extremal Core (`3n ≤ |F| + C₂`)** — eventually every Erdős–Lovász family of
   order `n` has size at least `3 * n - C₂`.
-/

namespace OMA.R_Erdos21_erdos_21_variants_three_n_R3

open Filter

/-- Exact base values `f 1 = 1 ∧ f 2 = 3` and `sInf`-elimination upper/lower bounds for
`Erdos21.f`. -/
def H1 : Prop :=
  (Erdos21.f 1 = 1 ∧ Erdos21.f 2 = 3) ∧
  (∀ n u : ℕ, (∃ F : Finset (Finset ℕ), Erdos21.IsErdosLovaszFamily n F ∧ F.card ≤ u) →
    Erdos21.f n ≤ u) ∧
  (∀ n l : ℕ, (∃ F : Finset (Finset ℕ), Erdos21.IsErdosLovaszFamily n F) →
    (∀ F : Finset (Finset ℕ), Erdos21.IsErdosLovaszFamily n F → l ≤ F.card) →
    l ≤ Erdos21.f n)

/-- Upper construction core: there exist `C1, N1 : ℕ` such that every `n ≥ N1` admits an
Erdős–Lovász family of order `n` of cardinality at most `3 * n + C1`. -/
def H2 : Prop :=
  ∃ C1 N1 : ℕ, ∀ n ≥ N1, ∃ F : Finset (Finset ℕ),
    Erdos21.IsErdosLovaszFamily n F ∧ F.card ≤ 3 * n + C1

/-- Lower extremal core: there exist `C2, N2 : ℕ` such that for every `n ≥ N2`, every
Erdős–Lovász family `F` of order `n` satisfies `3 * n ≤ F.card + C2`. -/
def H3 : Prop :=
  ∃ C2 N2 : ℕ, ∀ n ≥ N2, ∀ F : Finset (Finset ℕ),
    Erdos21.IsErdosLovaszFamily n F → 3 * n ≤ F.card + C2

theorem main : H1 → H2 → H3 → type_of% @Erdos21.erdos_21.variants.three_n := by
  rintro ⟨_, hup, hlo⟩ ⟨C1, N1, h2⟩ ⟨C2, N2, h3⟩
  refine ⟨max C1 C2, ?_⟩
  filter_upwards [eventually_ge_atTop (max N1 N2)] with n hn
  have hn1 : N1 ≤ n := (le_max_left _ _).trans hn
  have hn2 : N2 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨F0, hF0, hF0card⟩ := h2 n hn1
  have hupper : Erdos21.f n ≤ 3 * n + max C1 C2 :=
    hup n (3 * n + max C1 C2) ⟨F0, hF0, by omega⟩
  have hlower_raw : 3 * n - max C1 C2 ≤ Erdos21.f n :=
    hlo n (3 * n - max C1 C2) ⟨F0, hF0⟩ (fun F hF => by have := h3 n hn2 F hF; omega)
  exact ⟨hupper, by omega⟩

end OMA.R_Erdos21_erdos_21_variants_three_n_R3
