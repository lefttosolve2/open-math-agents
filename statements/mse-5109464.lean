import Mathlib

/-!
# Rational points and sections on a family of genus-2 hyperelliptic curves

Source: https://math.stackexchange.com/questions/5109464/rational-points-and-sections-on-a-family-of-genus-2-hyperelliptic-curves
Credit: @ssepic

The family is `C_t : y² = f(x,a) g(x,a) h(x,a)` with
`f = x² + 2ax - (a² + 4)`, `g = a²x² - 2ax + (2 - a²)`, `h = (2 - a²)x² + 4ax - 8`
and `a = a(t) = (t² + 2t - 1)/(t² + 1)`. The three known sections `S1, S2, S3` are the ones
displayed in the question (each with both signs of `y`).

The question (as revised after the counterexample to the original Conjecture 2) states two
conjectures, formalized here as a conjunction:

1. Apart from the points at infinity, the only affine `ℚ(t)`-points of `C_t` (rational sections
   `(x(t), y(t)) ∈ C_t(ℚ(t))`) are `S1, S2, S3` (with `±y`). We read "nontrivial" as excluding only
   the points at infinity, which are not affine points and so are not quantified over; there are no
   other degenerate affine sections (`y = 0` would need a root of `f`, `g` or `h` in `ℚ(t)`, and none
   of their discriminants is a square in `ℚ(t)`).
2. For a nonsingular fibre (the source specifies `a ≠ ±1`; for rational `t` these are exactly the
   fibres where the sextic has a repeated root) every rational point `(x, y) ∈ C_t(ℚ)` satisfying the
   lifting condition (`x² - 8` is a square in `ℚ`, as defined in the question) arises from one of the
   three sections, i.e. is the specialisation at `t` of `S1`, `S2` or `S3` with one of the two signs.
   On these fibres the sections are defined (their denominators only vanish at `t = 0, ±1`, where
   `a(t) = ±1`, or at irrational `t`).
-/

namespace OMA.S_mse_5109464

variable {K : Type*} [Field K]

/-- The parameter `a(t) = (t² + 2t - 1)/(t² + 1)`. -/
def aOf (t : K) : K := (t ^ 2 + 2 * t - 1) / (t ^ 2 + 1)

/-- `f(x,a) = x² + 2ax - (a² + 4)`. -/
def f (x a : K) : K := x ^ 2 + 2 * a * x - (a ^ 2 + 4)

/-- `g(x,a) = a²x² - 2ax + (2 - a²)`. -/
def g (x a : K) : K := a ^ 2 * x ^ 2 - 2 * a * x + (2 - a ^ 2)

/-- `h(x,a) = (2 - a²)x² + 4ax - 8`. -/
def h (x a : K) : K := (2 - a ^ 2) * x ^ 2 + 4 * a * x - 8

/-- The curve `C_t : y² = f(x,a) g(x,a) h(x,a)` with `a = a(t)`, as a predicate on affine points. -/
def OnCurve (t x y : K) : Prop := y ^ 2 = f x (aOf t) * g x (aOf t) * h x (aOf t)

/-- The `x`-coordinates of the sections `S1, S2, S3`. -/
def Sx (t : K) : Fin 3 → K
  | 0 => (t ^ 2 + 2 * t + 3) * (3 * t ^ 2 - 2 * t + 1) / (2 * (t ^ 2 + 1) * (t ^ 2 + 2 * t - 1))
  | 1 => (t ^ 2 - 2 * t + 3) / (2 * (t - 1))
  | 2 => (3 * t ^ 2 + 2 * t + 1) / (2 * t * (t + 1))

/-- The `y`-coordinates (with the `+` sign) of the sections `S1, S2, S3`. -/
def Sy (t : K) : Fin 3 → K
  | 0 => (-1 - 2 * t + t ^ 2) ^ 7 / (8 * (1 + t ^ 2) ^ 5 * (-1 + 2 * t + t ^ 2) ^ 2)
  | 1 => (t ^ 2 - 2 * t - 1) ^ 3 * (t ^ 2 + 2 * t - 1) ^ 2 / (8 * (t - 1) ^ 3 * (t ^ 2 + 1) ^ 2)
  | 2 => (-1 - 2 * t + t ^ 2) ^ 3 * (-1 + 2 * t + t ^ 2) ^ 2 /
      (8 * t ^ 3 * (1 + t) ^ 3 * (1 + t ^ 2) ^ 2)

/-- The point `(x, y)` is one of the six points `S1±, S2±, S3±` at parameter `t`. -/
def FromSection (t x y : K) : Prop :=
  ∃ i : Fin 3, x = Sx t i ∧ (y = Sy t i ∨ y = -Sy t i)

theorem main :
    -- Conjecture 1: the only affine rational sections over `ℚ(t)` are `S1, S2, S3`.
    (∀ x y : RatFunc ℚ, OnCurve RatFunc.X x y → FromSection RatFunc.X x y) ∧
    -- Conjecture 2: on nonsingular fibres, rational points satisfying the lifting condition
    -- all come from the three sections.
    (∀ t : ℚ, aOf t ≠ 1 → aOf t ≠ -1 →
      ∀ x y : ℚ, OnCurve t x y → (∃ r : ℚ, r ^ 2 = x ^ 2 - 8) → FromSection t x y) := by
  sorry

end OMA.S_mse_5109464
