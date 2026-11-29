import Mathlib

/-!
# Spectral Theory of the Nazarov–Sklyanin Lax Operator

Source: https://arxiv.org/abs/2211.01586
Credit: @marcusbuffett

Conjecture 4.2 of Mickler and Moll. The coefficients in the basis
`V_μ w^l` belong to ℤ[ε₁, ε₂]. Work at the two independent formal
parameters, with rational functions over ℂ as the ambient field.
-/

namespace OMA.S_arxiv_2211_01586

open scoped BigOperators

abbrev IntParams := MvPolynomial (Fin 2) ℤ
abbrev ComplexParams := MvPolynomial (Fin 2) ℂ
abbrev Params := FractionRing ComplexParams

noncomputable def includeInt : IntParams →+* Params :=
  (algebraMap ComplexParams Params).comp (MvPolynomial.map (Int.castRingHom ℂ))

noncomputable def eps₁ : IntParams := MvPolynomial.X 0
noncomputable def eps₂ : IntParams := MvPolynomial.X 1

/-- The index `i` represents `V_(i+1)`. The last slot is unused in
degree `n`, so that the index of `V₁` is available even for `n = 0`. -/
abbrev Exponents (n : ℕ) := Fin (n + 1) → ℕ

abbrev Coefficients (n : ℕ) := ℕ → Exponents n → Params

def weight {n : ℕ} (m : Exponents n) : ℕ :=
  ∑ i, (i.val + 1) * m i

def raise {n : ℕ} (m : Exponents n) (i : Fin (n + 1)) : Exponents n :=
  Function.update m i (m i + 1)

def lower {n : ℕ} (m : Exponents n) (i : Fin (n + 1)) : Exponents n :=
  Function.update m i (m i - 1)

/-- The coefficient form of (1.5), with ε = ε₁ + ε₂ and ℏ = −ε₁ε₂.
The second sum lowers the exponent of `w`, implementing the projection
that discards negative powers of `w`. -/
noncomputable def lax {n : ℕ} (f : Coefficients n) (l : ℕ)
    (m : Exponents n) : Params :=
  includeInt ((l : IntParams) * (eps₁ + eps₂)) * f l m +
    (∑ i : Fin (n + 1), if i.val + 1 ≤ l then
        includeInt (-(eps₁ * eps₂) * (i.val + 1 : ℕ) * (m i + 1 : ℕ)) *
          f (l - (i.val + 1)) (raise m i)
      else 0) +
    ∑ i : Fin (n + 1), if 0 < m i then f (l + (i.val + 1)) (lower m i) else 0

def size (shape : YoungDiagram) : ℕ := shape.cells.card

abbrev Box (shape : YoungDiagram) := {b : ℕ × ℕ // b ∈ shape.cells}

abbrev BoxPair (shape : YoungDiagram) := Box shape × Box shape

/-- Boxes required to have distinct entries in the Knop–Sahi tableau formula.
Coordinates are row and column, in that order, starting at zero. -/
def attacking {shape : YoungDiagram} (a b : Box shape) : Prop :=
  (a.val.2 = b.val.2 ∧ a.val.1 < b.val.1) ∨
    (b.val.2 = a.val.2 + 1 ∧ a.val.1 < b.val.1)

def horizontal {shape : YoungDiagram} (a b : Box shape) : Prop :=
  a.val.1 = b.val.1 ∧ b.val.2 = a.val.2 + 1

noncomputable def equalityGraph {shape : YoungDiagram} (edges : Finset (BoxPair shape)) :
    SimpleGraph (Box shape) :=
  SimpleGraph.fromRel fun a b => (a, b) ∈ edges

noncomputable def componentSize {shape : YoungDiagram} {edges : Finset (BoxPair shape)}
    (c : (equalityGraph edges).ConnectedComponent) : ℕ :=
  c.supp.ncard

noncomputable def componentCount {shape : YoungDiagram} (edges : Finset (BoxPair shape)) : ℕ :=
  Nat.card (equalityGraph edges).ConnectedComponent

noncomputable def componentExponents {shape : YoungDiagram}
    (edges : Finset (BoxPair shape)) : Exponents (size shape) :=
  fun i => Set.ncard {c : (equalityGraph edges).ConnectedComponent |
    componentSize c = i.val + 1}

/-- The numerator of `d_λ(b) - 1` after α = ε₁ / (−ε₂), for the
right-hand box of a horizontal adjacency. -/
noncomputable def hookAdjustment (shape : YoungDiagram) (b : Box shape) : IntParams :=
  (shape.rowLen b.val.1 - b.val.2 : ℕ) * eps₁ -
    (shape.colLen b.val.2 - (b.val.1 + 1) : ℕ) * eps₂

/- The Knop–Sahi formula (https://arxiv.org/abs/q-alg/9610016, Theorem 5.1)
in the rescaled power sums of (1.7). Expand each critical-box factor as
`1 + (d_λ(b) - 1) * 1_{equal}`, and each attacking inequality by
inclusion–exclusion. The chosen equalities identify boxes in connected
components. Summing a shared tableau label gives one power sum per component.
Horizontal equalities alone form a forest, so the number of those equalities
plus the number of components after all identifications is at most |λ|.
Consequently (1.7) leaves only nonnegative powers of −ε₂. -/
noncomputable def jackCoeff (shape : YoungDiagram) (m : Exponents (size shape)) :
    IntParams := by
  classical
  let horizontalPairs : Finset (BoxPair shape) :=
    Finset.univ.filter fun e => horizontal e.1 e.2
  let attackingPairs : Finset (BoxPair shape) :=
    Finset.univ.filter fun e => attacking e.1 e.2
  exact ∑ h ∈ horizontalPairs.powerset, ∑ a ∈ attackingPairs.powerset,
    let edges := h ∪ a
    if componentExponents edges = m then
      (-1 : IntParams) ^ a.card *
        (-eps₂) ^ (size shape - h.card - componentCount edges) *
        ∏ e ∈ h, hookAdjustment shape e.2
    else 0

/-- Corner coordinates here are row and column, to match `YoungDiagram`.
The content uses the column for ε₁ and the row for ε₂. -/
def addable (shape : YoungDiagram) (s : ℕ × ℕ) : Prop :=
  s ∉ shape.cells ∧ ∃ μ : YoungDiagram, μ.cells = insert s shape.cells

noncomputable def content (s : ℕ × ℕ) : IntParams := s.2 * eps₁ + s.1 * eps₂

noncomputable def jackAtZero (shape : YoungDiagram) : Coefficients (size shape) :=
  fun l m => if l = 0 then includeInt (jackCoeff shape m) else 0

/-- The cyclic subspace generated by `j_λ` under the Lax operator. -/
noncomputable def cyclic (shape : YoungDiagram) : Submodule Params (Coefficients (size shape)) :=
  Submodule.span Params (Set.range fun k : ℕ => (lax^[k]) (jackAtZero shape))

theorem main :
    ∀ (shape : YoungDiagram) (s : ℕ × ℕ), addable shape s →
      ∀ f : Coefficients (size shape), f ∈ cyclic shape →
        (∀ l m, l + weight m ≠ size shape → f l m = 0) →
        (∀ m, f 0 m = includeInt (jackCoeff shape m)) →
        (∀ l m, lax f l m = includeInt (content s) * f l m) →
        ∀ l m, ∃ p : IntParams, includeInt p = f l m := by sorry

end OMA.S_arxiv_2211_01586
