import Mathlib

/-!
# Possible homogeneity of infinite dimensional Sierpinski carpet analogues?

Source: https://mathoverflow.net/questions/89469 (question by David Feldman).

The source: "Start with the Hilbert cube `H = I^ω`, thinking of its coordinates as written in
ternary expansion. Construct subsets `S_n` by removing points from `H` if for any `m`, at least
`n` of the coordinates *must* have a ternary digit equal `1` in the `m`-th place. ... If I
understand correctly, the natural actions of the autohomeomorphism group of the standard
Sierpinski carpet has just two orbits and the natural action of the autohomeomorphism group of
the Hilbert cube (surprisingly) has just one orbit. So how many orbits for `S_n, n>1`, under
natural actions by their autohomeomorphism groups?"

What is stated. The source asks for the number of orbits of the autohomeomorphism group of `S_n`
acting on `S_n`, for `n > 1`, and gives no conjectured number. The title asks whether these
spaces are homogeneous. `main` states the homogeneity reading: for every `n > 1` the
autohomeomorphism group of `S_n` acts transitively on `S_n`, i.e. `S_n` has exactly one orbit
(equivalently, at most one orbit). This is a reading chosen for review: a different count of
orbits would not be expressed by `main`.

Conventions.
- `I^ω` is `ℕ → unitInterval` with the product topology.
- A point `x` lies in `S_n` iff there is a choice of ternary digit sequences `d k : ℕ → Fin 3`,
  one per coordinate `k`, with `x k = ∑ₘ d k m / 3^(m+1)` (`HasSum`), such that for every place
  `m` there is no set of `n` distinct coordinates all having digit `1` in place `m`
  ("at least `n` coordinates have digit `1`", finitely or infinitely many, is the same as "there
  is an `n`-element set of coordinates with digit `1`"). The source's emphasised "*must*" refers
  to points with two ternary expansions: a point is removed only if the `n` digits `1` occur
  whatever expansions are chosen. Every `t ∈ [0, 1]` has an expansion whose digits `1` are
  exactly the places where all its expansions have digit `1`, so choosing expansions
  existentially, as here, gives the same set. With this reading `S_1` is a product of Cantor
  sets and `S_0` is empty, as in the source.
- The autohomeomorphism group of `S_n` is `S_n ≃ₜ S_n` (a subspace of `I^ω`).
-/

namespace OMA.S_mo_89469

/-- `x : I^ω` lies in `S_n`: it has ternary expansions, one digit sequence `d k : ℕ → Fin 3`
for each coordinate `k`, such that for every place `m` there is no set of `n` distinct
coordinates all having ternary digit `1` in place `m`. -/
def HasDigitBoundedExpansion (n : ℕ) (x : ℕ → unitInterval) : Prop :=
  ∃ d : ℕ → ℕ → Fin 3,
    (∀ k : ℕ, HasSum (fun m : ℕ => ((d k m : ℕ) : ℝ) / 3 ^ (m + 1)) (x k : ℝ)) ∧
      ∀ m : ℕ, ¬ ∃ S : Finset ℕ, S.card = n ∧ ∀ k ∈ S, d k m = 1

/-- The subset `S_n` of the Hilbert cube `I^ω`, obtained by removing the points that have at
least `n` coordinates with ternary digit `1` in some common place. -/
def sierpinskiAnalogue (n : ℕ) : Set (ℕ → unitInterval) :=
  {x | HasDigitBoundedExpansion n x}

/-- For every `n > 1`, the autohomeomorphism group of `S_n` acts transitively on `S_n`:
for all points `x`, `y` of `S_n` there is a self-homeomorphism `h` of `S_n` with `h x = y`. -/
theorem main :
    ∀ n : ℕ, 1 < n → ∀ x y : sierpinskiAnalogue n,
      ∃ h : sierpinskiAnalogue n ≃ₜ sierpinskiAnalogue n, h x = y := by
  sorry

end OMA.S_mo_89469
