import Mathlib.Data.Real.Basic

/-!
# An almost quadratic whose larger root jumps from 2^26 to 1

Source: https://mathoverflow.net/questions/350163
Credit: @siddsg7.

There is a numerical obstruction even with exactly two distinct
positive solutions and exponents fixed within the specified ranges.
Take 25/26, 1, 51/26 and 2. The ordinary real domain is x ≥ 0.
Use the bijective substitution x=t^26, t ≥ 0, so all the powers
become integer powers. Increase the linear coefficient by h and
decrease the constant by h. For h=0 the two roots are 1 and 2^26.
For EVERY sufficiently small positive h they are 1 and a number in (0,1).

Consequently no finite-precision algorithm given arbitrary-accuracy
coefficient approximations can always return even the larger root
to absolute error one under the promise alone. On the h=0 transcript
of exact integer replies, any finite list of positive tolerances is
also compatible with small positive h. This obstruction persists with
any budget of transcendental evaluations and with repeated copies of
the same equation. It concerns approximate data, not exact equality
oracles. It also explains why quadratic rounding may be unreliable.

For the practical simple-root case with sign brackets one can sample
on x=exp(j/N). Precompute exp(1/N) and exp(k_i/N) once, then use
integer powers and arithmetic on the grid. Refining each sign bracket
to adjacent grid indices gives a multiplicative gap exp(1/N). Choose
N for the desired relative accuracy. The bracket hypothesis matters.
-/
namespace OMA.S_mo_350163
noncomputable section

def value (h t : ℝ) :=
  1292533099900435753*t^52 - 2693152587636538638*t^51 +
  (7555783215568182608658457 + h)*t^26 -
  7858011738628478927372340*t^25 + (302229923679784054816768 - h)

def Claim : Prop :=
  (∀ t : ℝ, 0 ≤ t → (value 0 t = 0 ↔ t = 1 ∨ t = 2)) ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ h : ℝ, 0 < h → h < ε →
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ ∀ t : ℝ, 0 ≤ t →
      (value h t = 0 ↔ t = u ∨ t = 1)
end
theorem main : Claim := by
  sorry
end OMA.S_mo_350163
