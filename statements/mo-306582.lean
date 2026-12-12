import Mathlib

/-!
# Which finite sets could be packed into a square?

Source: https://mathoverflow.net/questions/306582
Credit: @mbilenko03

## Problem statement (from the source)

Inspired by Adam P. Goucher's 2D visualization of the finite levels of the von Neumann hierarchy
(Complex Projective 4-Space, 2013), Morteza Azad defines a recursive 2D pixel representation of
hereditarily finite sets (`a ∈ V_ω`):

* The empty set `∅ = {}` is represented as a square-shaped wall surrounding a single pixel (a
  `3 × 3` square of pixels: `1 × 1` interior surrounded by an `8`-pixel wall).
* Given 2D representations for distinct finite sets `a₀, …, a_k`, a 2D representation for
  `b = {a₀, …, a_k}` is obtained by packing the representations of `a₀, …, a_k` in the pixel
  plane `ℤ × ℤ` and enclosing them with a single closed wall such that the distance between the
  wall and the sets inside it, as well as all gaps between neighboring sets, are exactly `1` pixel
  wide (Chebyshev distance `1`).
* A finite set is called *square* if it admits a square-shaped 2D representation (for example,
  `0 = {}` as a `3 × 3` square and `1 = {{}}` as a `7 × 7` square, whereas `2 = {{}, {{}}}` has
  no square representation).

The source poses three questions:
1. Is there a characterization of all square finite sets?
2. Is there any square natural number or finite level of von Neumann's hierarchy except `0, 1`
   and `V_0, V_1`? If yes, are there infinitely many of them?
3. Is there a natural number `n` such that for any `a ∈ V_ω`, if `|a| ≥ n` then `a` is square?

## Formalization notes

* **Choice of main statement:** Question 1 is an open-ended characterization question. Question 3
  has a negative answer under the tight `1`-pixel-gap wall convention for every cardinality
  `n ≥ 2` (taking `{s_0, …, s_{n-2}, s_M}` where `s_0 = ∅`, `s_{k+1} = {s_k}`, and `M` is large,
  a single gigantic `(4M+3) × (4M+3)` square child cannot be completed to a larger square by
  `n - 1` tiny siblings; also observed in desk note `#644788`). We therefore formalize the
  primary open existence question of Question 2: whether there exists `n ≥ 2` such that the
  von Neumann natural number `n` (`(n : Ordinal.{0}).toZFSet`) or the finite von Neumann level
  `V_n` (`ZFSet.vonNeumann (n : Ordinal.{0})`) is square.
* **No element repetition:** Following the author's reply to Joel David Hamkins in the MathOverflow
  comments, each element of `b` appears exactly once in a representation of `b` (preserving
  hereditary mass).
* **Exact 2D pixel-packing rules (verified against all 115 nested sets in Goucher's `V_0`–`V_4`
  diagram):** Representing each set by its total occupied pixel footprint `F ⊆ ℤ × ℤ` (interior
  union wall), let `dilate1` be the `1`-pixel Chebyshev dilation. For `b = ∅`, `F = dilate1 {p}`
  for some pixel `p`. For nonempty finite `b` with distinct elements `elems` and footprints `rep`,
  let `U = ⋃ x ∈ elems, rep x`, interior `I = dilate1 U`, outer wall `W = dilate1 I \ I`, and
  footprint `F = dilate1 I = I ∪ W`. Validity requires:
  1. pairwise `1`-pixel separation: `Disjoint (rep x) (dilate1 (rep y))` for `x ≠ y`;
  2. gap-adjacency connectivity: the graph on `elems` connecting `x ≠ y` when
     `dilate1 (rep x)` and `dilate1 (rep y)` intersect (Chebyshev distance `2`) is connected;
  3. simple closed wall: `W` is `4`-connected and every pixel of `W` has `4`-degree `2` in `W`
     (ensuring a single simple closed curve with no holes, spikes, or self-pinches);
  4. exact `1`-pixel corridors: `I \ U` contains no `2 × 2` white block.
-/

namespace OMA.S_mo_306582

/-- The `1`-pixel Chebyshev dilation (closed `ℓ∞`-ball of radius `1`) of a finite pixel set. -/
def dilate1 (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S.biUnion fun p =>
    ({p.1 - 1, p.1, p.1 + 1} : Finset ℤ) ×ˢ ({p.2 - 1, p.2, p.2 + 1} : Finset ℤ)

/-- `4`-adjacency on the integer pixel grid `ℤ × ℤ`. -/
def adj4 (p q : ℤ × ℤ) : Prop :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1

/-- The `4`-neighbor graph restricted to a finite pixel set `W`. -/
def wallGraph (W : Finset (ℤ × ℤ)) : SimpleGraph {w // w ∈ W} where
  Adj u v := adj4 u.1 v.1
  symm := ⟨fun u v h => by
    unfold adj4 at h ⊢
    rw [← Int.natAbs_neg (v.1.1 - u.1.1), neg_sub,
      ← Int.natAbs_neg (v.1.2 - u.1.2), neg_sub]
    exact h⟩
  loopless := ⟨fun u h => by
    unfold adj4 at h
    simp at h⟩

/-- Number of `4`-neighbors of `p` lying in `W`. -/
def deg4 (W : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  (W.filter fun q => (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1).card

/-- A wall `W` is a single simple closed `4`-connected curve on `ℤ × ℤ`. -/
def SimpleWall (W : Finset (ℤ × ℤ)) : Prop :=
  (wallGraph W).Connected ∧ ∀ w ∈ W, deg4 W w = 2

/-- The gap-adjacency graph on the elements of a set, joining distinct elements whose footprints
are at Chebyshev distance `2` (sharing a `1`-pixel gap). -/
def gapGraph (elems : Finset ZFSet.{0}) (rep : ZFSet.{0} → Finset (ℤ × ℤ)) :
    SimpleGraph {x // x ∈ elems} where
  Adj x y := x ≠ y ∧ (dilate1 (rep x.1) ∩ dilate1 (rep y.1)).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A corridor pixel set contains no `2 × 2` block of pixels (every gap is `1` pixel wide). -/
def NoTwoByTwo (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p : ℤ × ℤ, ¬ (p ∈ S ∧ (p.1 + 1, p.2) ∈ S ∧ (p.1, p.2 + 1) ∈ S ∧ (p.1 + 1, p.2 + 1) ∈ S)

/-- `IsRep b F` holds when `F ⊆ ℤ × ℤ` is the total pixel footprint (interior union wall) of a
valid recursive 2D pixel-packing representation of the hereditarily finite set `b`. -/
inductive IsRep : ZFSet.{0} → Finset (ℤ × ℤ) → Prop
  | empty (p : ℤ × ℤ) :
      IsRep ∅ (dilate1 {p})
  | nonempty (b : ZFSet.{0}) (elems : Finset ZFSet.{0}) (rep : ZFSet.{0} → Finset (ℤ × ℤ)) :
      elems.Nonempty →
      (∀ x : ZFSet.{0}, x ∈ b ↔ x ∈ elems) →
      (∀ x ∈ elems, IsRep x (rep x)) →
      (∀ x ∈ elems, ∀ y ∈ elems, x ≠ y → Disjoint (rep x) (dilate1 (rep y))) →
      (gapGraph elems rep).Connected →
      SimpleWall (dilate1 (dilate1 (elems.biUnion rep)) \ dilate1 (elems.biUnion rep)) →
      NoTwoByTwo (dilate1 (elems.biUnion rep) \ elems.biUnion rep) →
      IsRep b (dilate1 (dilate1 (elems.biUnion rep)))

/-- `F` is a filled axis-aligned `s × s` square of pixels (`s > 0`). -/
def IsSquareRegion (F : Finset (ℤ × ℤ)) : Prop :=
  ∃ (x y : ℤ) (s : ℕ), 0 < s ∧ F = Finset.Ico x (x + s) ×ˢ Finset.Ico y (y + s)

/-- A set `a` is *square* if it admits a square-shaped 2D pixel-packing representation. -/
def IsSquareSet (a : ZFSet.{0}) : Prop :=
  ∃ F : Finset (ℤ × ℤ), IsRep a F ∧ IsSquareRegion F

/-- Question 2 of MathOverflow #306582: there exists a natural number `n ≥ 2` such that either
the von Neumann natural number `n` or the finite von Neumann level `V_n` is square. -/
theorem main :
    ∃ n : ℕ, 2 ≤ n ∧
      (IsSquareSet ((n : Ordinal.{0}).toZFSet) ∨
        IsSquareSet (ZFSet.vonNeumann (n : Ordinal.{0}))) := by
  sorry

end OMA.S_mo_306582
