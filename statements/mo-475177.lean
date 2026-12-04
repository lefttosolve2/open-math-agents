import Mathlib

/-!
# Problem Deducing the value of Quadratic Hilbert Symbol from Explicit Formulas

Source: https://mathoverflow.net/questions/475177
Credit: @bufoproover

Deduce the classical value of the quadratic Hilbert symbol `(u, 2)` over `ℚ₂`
from the explicit reciprocity formula of Henniart. Here `u` ranges over all
units of `ℤ₂`. Write `u = ∑_{n ≥ 0} aₙ 2ⁿ` with binary digits `aₙ` and
`a₀ = 1`, and put `f(X) = ∑_{n ≥ 0} aₙ Xⁿ`. The digit `aₙ` is the least
nonnegative representative of `u` modulo `2^(n+1)`, divided by `2ⁿ` with
integer quotient.

Use the Artin–Hasse–Shafarevich logarithm
`l(f) = (1/2) log(f² / Δ(f))`, where `log` is the formal logarithm and
`Δ` fixes the coefficients over `ℚ₂` and sends `X` to `X²`. The post also
describes this logarithm in the form `(1 - Δ/2) log(f)`.

The required residue `r` is the coefficient of `X⁻¹` in `ρ l(f) / X`.
Use the reciprocity expansion `ρ = -1/2 - ∑_{j ≥ 0} 2ʲ X^(-j-2)`,
whose negative-power coefficients tend to zero 2-adically, rather than
the ordinary Laurent expansion at zero. The coefficient is taken by
2-adically summing the full convolution for that degree.

Show that the sign obtained from the residue is the Hilbert symbol and
equals the classical sign `(-1)^((u² - 1)/8)`. Both exponents are read
modulo 2, using the representatives 0 and 1. The Hilbert symbol `(a, b)`
is `+1` if `z² = a x² + b y²` has a solution in `ℚ₂` with at least one of
`x`, `y`, and `z` nonzero, and is `-1` otherwise.
-/

namespace OMA.S_mo_475177

variable [Fact (Nat.Prime 2)]

noncomputable def digitSeries (u : PadicInt 2) : PowerSeries (Padic 2) :=
  PowerSeries.mk fun n =>
    (((PadicInt.toZModPow (n + 1) u).val / 2 ^ n : ℕ) : Padic 2)

noncomputable def artinHasseLog (f : PowerSeries (Padic 2)) : PowerSeries (Padic 2) :=
  let Δf := PowerSeries.expand (R := Padic 2) 2 (by decide) f
  PowerSeries.C ((2 : Padic 2)⁻¹) * PowerSeries.logOf (f ^ 2 * Δf⁻¹)

noncomputable def rhoCoeff (i : ℤ) : Padic 2 :=
  if i = 0 then -(1 / 2)
  else if i ≤ -2 then -((2 : Padic 2) ^ (-i - 2).toNat)
  else 0

def IsReciprocityResidue (g : PowerSeries (Padic 2)) (r : PadicInt 2) : Prop :=
  HasSum (fun n : ℕ => rhoCoeff (-(n : ℤ)) * PowerSeries.coeff n g) (r : Padic 2)

noncomputable def hilbertSymbol (a b : Padic 2) : Padic 2 := by
  classical
  exact if ∃ x y z : Padic 2,
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2
    then 1 else -1

theorem main : ∀ u : (PadicInt 2)ˣ,
    ∃ r e : PadicInt 2,
      IsReciprocityResidue (artinHasseLog (digitSeries u.val)) r ∧
      (e : Padic 2) = ((u.val : Padic 2) ^ 2 - 1) / 8 ∧
      hilbertSymbol (u.val : Padic 2) 2 = (-1 : Padic 2) ^ (PadicInt.toZMod r).val ∧
      (-1 : Padic 2) ^ (PadicInt.toZMod r).val =
        (-1 : Padic 2) ^ (PadicInt.toZMod e).val := by
  sorry

end OMA.S_mo_475177
