import Mathlib

/-!
# A351727: Decimal expansion of e^^e (tetration of the base e = 2.718281828... of height e), using H. Kneser's proposal for a tetration function.

Source: https://oeis.org/A351727
Credit: @SirMacke

OEIS comment (Hugo Pfoertner, Feb 22 2022): "A conjectured more accurate value of e^^e is
2075.968335058065833574392795134533608218230677029314707635083348823037593106577919477912677373356093134821...
obtained with S. Levenstein's PARI program fatou.gp, but its accuracy needs an independent assessment."

Conventions chosen (the source gives no formal definition of Kneser's function):

* Kneser's tetration of base `e` is taken through the uniqueness characterization of
  Paulsen and Cowgill (Adv. Comput. Math. 43 (2017), doi 10.1007/s10444-017-9524-1), which the
  OEIS entry's references rely on: it is the function `F`, holomorphic on the complex plane
  minus the cut `z ≤ -2` of the real axis, real on the real axis for `x > -2`, with `F 0 = 1`,
  `F (z + 1) = exp (F z)`, and `F (x + i y) → L` as `y → +∞`, `F (x + i y) → conj L` as
  `y → -∞` for every real `x`, where `L ≈ 0.318 + 1.337 i` is the fixed point of `exp` with
  imaginary part in `(0, π)`.
* `e^^e` is the value `F e`.
* The trailing dots of the source are read as truncation: the 4 + 102 digits printed are the
  integer part and the first 102 decimal digits of `e^^e`.

The statement includes the existence of such an `F`, so that it is not vacuous.
-/

namespace OMA.S_oeis_a351727

open Filter Topology

/-- The complex plane minus the cut `{x : x real, x ≤ -2}`. -/
def slitPlane : Set ℂ := {z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ -2)}

/-- `F` is Kneser's tetration of base `e` (Paulsen–Cowgill uniqueness characterization). -/
def IsKneserTetration (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F slitPlane ∧
  F 0 = 1 ∧
  (∀ z ∈ slitPlane, F (z + 1) = Complex.exp (F z)) ∧
  (∀ x : ℝ, -2 < x → (F (x : ℂ)).im = 0) ∧
  ∃ L : ℂ, Complex.exp L = L ∧ 0 < L.im ∧ L.im < Real.pi ∧
    ∀ x : ℝ,
      Tendsto (fun y : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 L) ∧
      Tendsto (fun y : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I)) atBot
        (𝓝 ((starRingEnd ℂ) L))

theorem main :
    (∃ F : ℂ → ℂ, IsKneserTetration F) ∧
    ∀ F : ℂ → ℂ, IsKneserTetration F →
      ⌊(F ((Real.exp 1 : ℝ) : ℂ)).re * (10 : ℝ) ^ 102⌋ =
        (2075968335058065833574392795134533608218230677029314707635083348823037593106577919477912677373356093134821 : ℤ) := by
  sorry

end OMA.S_oeis_a351727
