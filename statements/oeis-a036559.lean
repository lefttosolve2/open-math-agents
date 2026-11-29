import Mathlib

/-!
# A036559: Squared distances that cannot arise in any Barlow packing of spheres of diameter sqrt(3) (the scale being the simplest one that ma

Source: https://oeis.org/A036559
Credit: @K0-3A

The entry (by J. H. Conway and N. J. A. Sloane) lists the squared distances that occur in no
Barlow packing of spheres of diameter `√3`:
`1, 2, 4, 5, 7, 10, 13, 14, 16, 23, 26, 28, 38, 40, 42, 52, 58, 64, 74, 90, 104, ...`
It is the complement of A036558 (the squared distances that do occur in some Barlow packing,
`0, 3, 6, 8, 9, 11, 12, ...`). Its FORMULA field states the conjecture:

  Conjectured to consist of `4^n` times `1` or `7` or `13` or `16k + 10`, together with
  `2, 5, 14, 23, 38, 230`.

We state it as an equality of subsets of `ℕ`: a natural number `N` is a squared distance of no
Barlow packing if and only if `N = 4^n * m` with `n ≥ 0` and `m ∈ {1, 7, 13}` or `m = 16k + 10`
(`k ≥ 0`), or `N ∈ {2, 5, 14, 23, 38, 230}`.

Model of a Barlow packing (spheres of diameter `√3`, the OEIS scale).
* A Barlow packing is a stacking of hexagonal (triangular-lattice) layers of touching spheres,
  each layer in one of the three positions `A`, `B`, `C`, consecutive layers in different
  positions. It is given by a bi-infinite stacking sequence `pos : ℤ → Fin 3` with
  `pos (i + 1) ≠ pos i` (`0, 1, 2` stand for `A, B, C`); every such sequence is allowed.
* In-layer lattice: spacing `√3`, spanned by `u = (√3, 0)` and `w = (√3/2, 3/2)`. Position `A` is
  the lattice itself, `B` and `C` are its translates by `t` and `2t`, where `t = (√3/2, 1/2)` is
  the centroid of the lattice triangle `0, u, w` (`2t` is the centroid of `u, w, u + w`).
* Layer `i` lies in the plane at height `i * √2`: for spheres of diameter `d` the layer spacing is
  `d * √(2/3)`, here `√2`.
* So the centres of the packing are the points `m u + n w + (pos i) t + (i √2) e₃` with
  `i, m, n ∈ ℤ` (`centre (pos i) i m n` below), in `EuclideanSpace ℝ (Fin 3)`. Every Barlow
  packing of spheres of diameter `√3` is congruent to one of these, and squared distances are
  invariant under isometries.
* Nearest neighbours are at squared distance `3`: `|u|² = 3` within a layer, `|t|² + 2 = 3`
  between adjacent layers. This is the smallest scale with all squared distances integers: `3`
  and `8` (two `A` layers two apart) both occur, and `gcd(3, 8) = 1`.

Conventions.
* A squared distance is `dist p q ^ 2` for two centres `p, q` of the same packing. We do not ask
  for `p ≠ q`, so `0` occurs; this matches A036558, which starts with `0`, and A036559, which
  starts with `1`. For `N ≥ 1` this makes no difference.
* The squared distance between `centre c i m n` and `centre c' j m' n'` is
  `a² + ab + b² + 2(i - j)²` with `a = 2(m - m') + (n - n') + (c - c')` and `b = (n - n') - (m - m')`,
  where `a - b ≡ c - c' (mod 3)`. This gives A036558's FORMULA: the values of
  `x² + xy + y² + 2z²` with `N` a multiple of `3` when `|z| < 2`. (Same layer: same position;
  adjacent layers: different positions; layers at least two apart can be in either relation.)
-/

namespace OMA.S_oeis_a036559

/-- A Barlow packing, given by its stacking sequence: layer `i` is a hexagonal layer in position
`pos i` (`0, 1, 2` for `A, B, C`), and consecutive layers are in different positions. -/
structure BarlowStacking where
  /-- The position (`A`, `B` or `C`) of layer `i`. -/
  pos : ℤ → Fin 3
  /-- Consecutive layers are in different positions. -/
  pos_succ_ne : ∀ i : ℤ, pos (i + 1) ≠ pos i

/-- The centre `m u + n w + c t + (i √2) e₃` of a sphere in layer `i` when that layer is in
position `c`, with `u = (√3, 0)`, `w = (√3/2, 3/2)`, `t = (√3/2, 1/2)` (spheres of diameter `√3`). -/
noncomputable def centre (c : Fin 3) (i m n : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[√3 * m + √3 / 2 * n + √3 / 2 * (c.val : ℝ), 3 / 2 * n + 1 / 2 * (c.val : ℝ), √2 * i]

/-- The set of sphere centres of the Barlow packing `s`. -/
def BarlowStacking.centres (s : BarlowStacking) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ i m n : ℤ, p = centre (s.pos i) i m n}

/-- `N` arises as a squared distance in the Barlow packing `s`: two centres of `s` (not
necessarily distinct) are at squared Euclidean distance `N`. -/
def BarlowStacking.HasSqDist (s : BarlowStacking) (N : ℕ) : Prop :=
  ∃ p ∈ s.centres, ∃ q ∈ s.centres, dist p q ^ 2 = (N : ℝ)

/-- The conjectured value of A036559: `4^n` times `1`, `7`, `13` or `16k + 10` (`n, k ≥ 0`),
together with `2, 5, 14, 23, 38, 230`. -/
def conjecturedSet : Set ℕ :=
  {N | ∃ n m : ℕ, N = 4 ^ n * m ∧ (m = 1 ∨ m = 7 ∨ m = 13 ∨ ∃ k : ℕ, m = 16 * k + 10)} ∪
    {2, 5, 14, 23, 38, 230}

/-- Conjecture in OEIS A036559: the squared distances that arise in no Barlow packing of
spheres of diameter `√3` are exactly the numbers `4^n * m` with `m ∈ {1, 7, 13}` or
`m = 16k + 10`, together with `2, 5, 14, 23, 38, 230`. -/
theorem main :
    {N : ℕ | ∀ s : BarlowStacking, ¬ s.HasSqDist N} = conjecturedSet := by
  sorry

end OMA.S_oeis_a036559
