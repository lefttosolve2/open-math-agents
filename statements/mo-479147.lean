import Mathlib

/-!
# A combinatorial Dyson-Schwinger equation, tree diagrams, and compositional inversion of a Laurent series

Source: https://mathoverflow.net/questions/479147
Credit: @bufoproover

Jones and Yeats consider `X(z) = I − z B₊(X(z)⁻¹)` in the formal power
series over the Connes–Kreimer algebra of undecorated rooted trees. Here
`I` is the empty forest, `B₊` grafts the roots of a forest to a new root,
and the multiplicative inverse is expanded geometrically about `I`.

The source observes agreement of signs and integer coefficients in the
displayed expansions and asks for an explicit relation between this tree
expansion and the involutive partition polynomials of example III, also
discussed in OEIS A355201. These give the coefficients `bₙ` of the
compositional inverse at infinity of `f(z) = a₀ z + a₁ + a₂/z + ⋯`.
Both series are indexed from zero: `aₙ` and `bₙ` multiply `z^(1−n)`.
The coefficients are formal over a commutative ring, with `a₀` a unit.
With `t = 1/z` and `Y(t) = 1 − a₀ t f⁻¹(1/t)`, the inverse condition
is encoded by `Y(0) = 0` and the coefficientwise identity
`Y = ∑_{d≥0} a_{d+1} a₀^d t^(d+1) (1−Y)^(-d)`.

The explicit correspondence uses the geometric expansion as ordered lists
of children, then groups the resulting plane rooted trees by their
underlying unordered rooted tree. A plane tree is encoded by its parent
map in breadth-first order, with root zero, increasing sibling labels,
and the root's dummy parent edge excluded. For each unordered shape the
integer coefficient in `X` is minus the number of its plane versions:
the product of the child-count factorials divided by the number of
root-preserving automorphisms.

Replace the original factor `z` at a vertex with `k` children by
`[u^k] ∑_{d≥0} a_{d+1} a₀^d t^(d+1) (1−u)^(-d)`. For `d = 0` the
coefficient in `u` is one at `k = 0` and zero otherwise. Keep the signed
integer coefficient of each shape and multiply its vertex weights.
Then `b₀ = 1/a₀`, and for every `n ≥ 1`, `bₙ` is `1/a₀` times the
coefficient of `t^n` in the resulting sum over nonempty tree shapes.
Only trees with at most `n` vertices can contribute to that coefficient.
-/

namespace OMA.S_mo_479147

open scoped BigOperators

abbrev ParentMap (m : ℕ) := Fin (m + 1) → Fin (m + 1)

noncomputable def planeTrees (m : ℕ) : Finset (ParentMap m) := by
  classical
  exact Finset.univ.filter fun p =>
    p 0 = 0 ∧ Monotone p ∧ ∀ v, v ≠ 0 → p v < v

def preservesParents {m : ℕ} (p q : ParentMap m)
    (e : Equiv.Perm (Fin (m + 1))) : Prop :=
  e 0 = 0 ∧ ∀ v, e (p v) = q (e v)

noncomputable def unorderedTrees (m : ℕ) : Finset (Finset (ParentMap m)) := by
  classical
  exact (planeTrees m).image fun p =>
    (planeTrees m).filter fun q => ∃ e, preservesParents p q e

noncomputable def childCount {m : ℕ} (p : ParentMap m) (v : Fin (m + 1)) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : Fin (m + 1) => w ≠ 0 ∧ p w = v).card

noncomputable def dysonMultiplicity {m : ℕ} (p : ParentMap m) : ℕ := by
  classical
  exact (∏ v : Fin (m + 1), (childCount p v).factorial) /
    (Finset.univ.filter (preservesParents p p)).card

noncomputable def vertexWeight {R : Type*} [CommRing R]
    (a₀ : Rˣ) (a : ℕ → R) (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun
    | 0 => 0
    | d + 1 => (Nat.multichoose d k : R) * a (d + 1) * (a₀ : R) ^ d

noncomputable def reweightedTree {R : Type*} [CommRing R] {m : ℕ}
    (a₀ : Rˣ) (a : ℕ → R) (c : Finset (ParentMap m)) : PowerSeries R := by
  classical
  exact if h : ∃ p, p ∈ c then
    let p : ParentMap m := Classical.choose h
    PowerSeries.C (-(dysonMultiplicity p : R)) *
      (∏ v : Fin (m + 1), vertexWeight a₀ a (childCount p v))
  else 0

noncomputable def reweightedExpansion {R : Type*} [CommRing R]
    (a₀ : Rˣ) (a : ℕ → R) (N : ℕ) : PowerSeries R :=
  ∑ m ∈ Finset.range N, ∑ c ∈ unorderedTrees m, reweightedTree a₀ a c

noncomputable def inverseAtInfinity {R : Type*} [CommRing R]
    (a₀ : Rˣ) (a b : ℕ → R) : Prop :=
  let Y : PowerSeries R := 1 - PowerSeries.C (a₀ : R) * PowerSeries.mk b
  a 0 = (a₀ : R) ∧
    PowerSeries.constantCoeff Y = 0 ∧
    ∀ n : ℕ, PowerSeries.coeff n Y =
      ∑ d ∈ Finset.range n,
        a (d + 1) * (a₀ : R) ^ d *
          PowerSeries.coeff (n - (d + 1))
            ((PowerSeries.invOfUnit (1 - Y) (1 : Rˣ)) ^ d)

theorem main :
    ∀ {R : Type*} [CommRing R] (a₀ : Rˣ) (a b : ℕ → R),
      inverseAtInfinity a₀ a b →
        b 0 = (↑(a₀⁻¹) : R) ∧
          ∀ n : ℕ, b (n + 1) =
            (↑(a₀⁻¹) : R) *
              PowerSeries.coeff (n + 1) (reweightedExpansion a₀ a (n + 1)) := by
  sorry

end OMA.S_mo_479147
