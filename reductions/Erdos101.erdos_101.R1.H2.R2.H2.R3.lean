import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2

/-!
# Steiner Four-Line Packing, Univariate Bézout Restriction, and Star Caps for `Erdos101.R1.H2.R2.H2`

We decompose `OMA.R_Erdos101_erdos_101_R1_H2_R2.H2` into three unconditional
combinatorial and algebraic lemmas (`H1`, `H2`, `H3`) and an enriched open core (`H4`):

1. `H1` (Steiner four-point line pair packing): disjoint off-diagonal point pairs
   on distinct four-point lines yield `12 |A| ≤ |S|² - |S|`.
2. `H2` (univariate Bézout restriction along non-contained lines): for any
   parameterized line `t ↦ p₀ + t v` carrying at least one point where a polynomial
   `F` of total degree `≤ d` is nonzero, `F` vanishes at most `d` parameter values.
3. `H3` (first-moment incidence identity and point-star cap): the point-line
   degrees sum to `4 |A|` and each point `p ∈ S` satisfies `3 deg_A(p) ≤ |S| - 1`.
4. `H4` (subquadratic off-curve four-point line bound under Steiner, Bézout, and
   star invariants).
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- Steiner pair-packing bound for four-point lines of `S`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card

/-- Univariate Bézout root bound along any parameterized line not contained in `F = 0`. -/
def H2 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p₀ v : ℝ²) (t₀ : ℝ),
      MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ,
        (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d

/-- Point-line incidence total and per-vertex star degree cap on `A`. -/
def H3 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)

/-- Enriched off-curve four-point line bound with Steiner, univariate Bézout, and star invariants. -/
def H4 : Prop :=
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p₀ v : ℝ²) (t₀ : ℝ),
      MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ,
        (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0) →
          12 * A.card ≤ S.card * S.card - S.card →
          ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card →
          (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1) →
          (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4 d ε hε
  obtain ⟨N, hN⟩ := h4 h2 d ε hε
  refine ⟨N, fun n hn S hSn hNC F hF h4deg hd hvan A hA => ?_⟩
  have hfour : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL => (hA L hL).1
  have hst := h1 S A hfour
  obtain ⟨hinc, hcap⟩ := h3 S A hfour
  exact hN n hn S hSn hNC F hF h4deg hd hvan A hA hst hinc hcap

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3
