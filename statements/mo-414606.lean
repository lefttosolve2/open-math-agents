import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.Young.SemistandardTableau
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.S_mo_414606

/-- Two cells `p, q ∈ ℕ × ℕ` are edge-adjacent in the Young diagram grid. -/
def AreAdjCells (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ p.2 + 1 = q.2) ∨ (q.1 = p.1 ∧ q.2 + 1 = p.2) ∨
    (p.1 + 1 = q.1 ∧ p.2 = q.2) ∨ (q.1 + 1 = p.1 ∧ q.2 = p.2)

/-- An `n`-ribbon is an edge-connected set of `n` cells containing no `2 × 2` square. -/
def IsRibbon (n : ℕ) (R : Finset (ℕ × ℕ)) : Prop :=
  R.card = n ∧
    (∀ i j : ℕ, ¬ ((i, j) ∈ R ∧ (i + 1, j) ∈ R ∧ (i, j + 1) ∈ R ∧ (i + 1, j + 1) ∈ R)) ∧
    ∀ A : Finset (ℕ × ℕ), A ⊆ R → A.Nonempty → (R \ A).Nonempty →
      ∃ p ∈ A, ∃ q ∈ R \ A, AreAdjCells p q

/-- The skew diagram `lam / mu` is an `n`-ribbon. -/
def IsSkewRibbon (n : ℕ) (mu lam : YoungDiagram) : Prop :=
  mu ≤ lam ∧ IsRibbon n (lam.cells \ mu.cells)

/-- The head (northeast-most cell in English notation) of a ribbon `R`. -/
def IsRibbonHead (R : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  p ∈ R ∧ ∀ q ∈ R, p.1 ≤ q.1 ∧ q.2 ≤ p.2

/-- The tail (southwest-most cell in English notation) of a ribbon `R`. -/
def IsRibbonTail (R : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  p ∈ R ∧ ∀ q ∈ R, q.1 ≤ p.1 ∧ p.2 ≤ q.2

/-- A list `tiles` of `n`-ribbons tiles a horizontal `n`-ribbon strip `lam / mu`
(Carre--Leclerc 1995; Lascoux--Leclerc--Thibon 1997): `mu = nu_0 ≤ ... ≤ nu_k = lam` by
successive `n`-ribbon additions whose heads move weakly upward and strictly rightward. -/
def IsHorizRibbonStrip (n : ℕ) (mu lam : YoungDiagram)
    (tiles : List (Finset (ℕ × ℕ))) : Prop :=
  ∃ nu : ℕ → YoungDiagram,
    nu 0 = mu ∧ nu tiles.length = lam ∧
    (∀ s : Fin tiles.length,
      tiles.get s = (nu (s.1 + 1)).cells \ (nu s.1).cells ∧
      IsSkewRibbon n (nu s.1) (nu (s.1 + 1))) ∧
    ∀ s₁ s₂ : Fin tiles.length, s₁ < s₂ →
      ∀ h₁ h₂ : ℕ × ℕ,
        IsRibbonHead (tiles.get s₁) h₁ → IsRibbonHead (tiles.get s₂) h₂ →
          h₂.1 ≤ h₁.1 ∧ h₁.2 < h₂.2

/-- Semistandard `n`-ribbon tableaux of shape `lam` and partition content `gamma`: sequences of
horizontal `n`-ribbon strips for each letter `a : ℕ` with `gamma.rowLen a` ribbons, ascending
from `⊥` to `lam`. -/
def RibbonTableau (n : ℕ) (lam gamma : YoungDiagram) : Type :=
  { layers : ℕ → List (Finset (ℕ × ℕ)) //
    ∃ shape : ℕ → YoungDiagram,
      shape 0 = ⊥ ∧
      (∀ a : ℕ, (layers a).length = gamma.rowLen a ∧
        IsHorizRibbonStrip n (shape a) (shape (a + 1)) (layers a)) ∧
      ∃ d : ℕ, (∀ a : ℕ, d ≤ a → gamma.rowLen a = 0) ∧ shape d = lam }

/-- Column-reading precedence on ribbons (Carre--Leclerc 1995; Lascoux--Leclerc--Thibon 1997,
Section 7): in English coordinates `(row, col)`, columns are read left to right and bottom to top
(top to bottom in French notation), recording each ribbon once at its leftmost cell (tail). -/
def ColTailPrecedes (R₁ R₂ : Finset (ℕ × ℕ)) : Prop :=
  ∃ t₁ t₂ : ℕ × ℕ, IsRibbonTail R₁ t₁ ∧ IsRibbonTail R₂ t₂ ∧
    (t₁.2 < t₂.2 ∨ (t₁.2 = t₂.2 ∧ t₂.1 < t₁.1))

/-- A word `w : List ℕ` (in `0`-indexed letters `0, 1, 2, ...`) is Yamanouchi if in every right
factor (suffix) `s` of `w` and every `a : ℕ`, `s` has at least as many `a`s as `(a + 1)`s. -/
def IsYamanouchiWord (w : List ℕ) : Prop :=
  ∀ s : List ℕ, s <:+ w → ∀ a : ℕ, s.count (a + 1) ≤ s.count a

/-- A semistandard `n`-ribbon tableau `T` is Yamanouchi if its column reading word is a
Yamanouchi word. -/
def IsYamanouchiRibbonTableau {n : ℕ} {lam gamma : YoungDiagram}
    (T : RibbonTableau n lam gamma) : Prop :=
  ∃ items : List (ℕ × Finset (ℕ × ℕ)),
    items.Pairwise (fun x y => ColTailPrecedes x.2 y.2) ∧
    (∀ (a : ℕ) (R : Finset (ℕ × ℕ)), (a, R) ∈ items ↔ R ∈ T.1 a) ∧
    IsYamanouchiWord (items.map Prod.fst)

/-- Canonical padded abacus bead count `L = (lam.colLen 0 / n + 1) * n` and first-column
`beta`-number set `{lam_i + L - 1 - i : 0 ≤ i < L}`, together with the residue-`r` runner
quotient set `{b / n : b ∈ betaSet n lam, b % n = r}`. -/
def abacusLen (n : ℕ) (lam : YoungDiagram) : ℕ :=
  (lam.colLen 0 / n + 1) * n

/-- First-column `beta`-number set of `lam` padded to length `abacusLen n lam`. -/
def betaSet (n : ℕ) (lam : YoungDiagram) : Finset ℕ :=
  (Finset.range (abacusLen n lam)).image
    (fun i => lam.rowLen i + (abacusLen n lam - 1 - i))

/-- Quotient bead positions on runner `r` of the `n`-abacus of `lam`. -/
def runnerQuotSet (n : ℕ) (lam : YoungDiagram) (r : ℕ) : Finset ℕ :=
  ((betaSet n lam).filter (fun b => b % n = r)).image (fun b => b / n)

/-- A partition `lam` has empty `n`-core if it reduces to `⊥` by successive `n`-ribbon removals. -/
def HasEmptyNCore (n : ℕ) (lam : YoungDiagram) : Prop :=
  ∃ (k : ℕ) (nu : ℕ → YoungDiagram),
    nu 0 = ⊥ ∧ nu k = lam ∧ ∀ s : ℕ, s < k → IsSkewRibbon n (nu s) (nu (s + 1))

/-- The tuple `quot : Fin n → YoungDiagram` is the `n`-quotient of `lam`. -/
def IsNQuotient (n : ℕ) (lam : YoungDiagram) (quot : Fin n → YoungDiagram) : Prop :=
  ∀ r : Fin n,
    runnerQuotSet n lam r.1 =
      (Finset.range (runnerQuotSet n lam r.1).card).image
        (fun i => (quot r).rowLen i + ((runnerQuotSet n lam r.1).card - 1 - i)) ∧
    (quot r).colLen 0 ≤ (runnerQuotSet n lam r.1).card

/-- Schur polynomial `s_mu(x_0, ..., x_{N-1}) ∈ ℤ[x_0, x_1, ...]` as the monomial generating
function over semistandard Young tableaux of shape `mu` with entries in `{0, ..., N - 1}`. -/
noncomputable def schurPoly (N : ℕ) (mu : YoungDiagram) : MvPolynomial ℕ ℤ :=
  ∑ᶠ T : { T : SemistandardYoungTableau mu // ∀ i j : ℕ, (i, j) ∈ mu → T i j < N },
    ∏ p ∈ mu.cells, MvPolynomial.X (T.1 p.1 p.2)

/-- MathOverflow 414606 (eti902, 2022): for every `n ≥ 1` and every partition `lam` with empty
`n`-core and `n`-quotient `(lam^(1), ..., lam^(n))`, the Littlewood--Richardson coefficient of
`s_gamma` in `s_{lam^(1)} ... s_{lam^(n)}` equals the number of Yamanouchi semistandard `n`-ribbon
tableaux of shape `lam` and content `gamma`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∀ (lam : YoungDiagram) (quot : Fin n → YoungDiagram),
        HasEmptyNCore n lam →
        IsNQuotient n lam quot →
        ∀ c : YoungDiagram → ℕ,
          (∀ N : ℕ,
            ∏ r : Fin n, schurPoly N (quot r) =
              ∑ᶠ gamma : YoungDiagram,
                (c gamma : MvPolynomial ℕ ℤ) * schurPoly N gamma) →
          ∀ gamma : YoungDiagram,
            Nat.card { T : RibbonTableau n lam gamma // IsYamanouchiRibbonTableau T } =
              c gamma := by
  sorry

end OMA.S_mo_414606
