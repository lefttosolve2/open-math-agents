import Mathlib

/-!
# On the divisor function in a summation

Source: https://mathoverflow.net/questions/281065
Credit: @SirMacke

The question asks for the limit inferior and the limit superior (as `x → ∞`) of
$$f(x) = \sum_{d \le x,\ P^+(d) \le \sqrt{x}} \mu(d)\,\tau(d)\,\lfloor x/d \rfloor,$$
where `μ` is the Möbius function, `τ(d)` the number of positive divisors of `d`, `⌊·⌋` the floor
function, and `P⁺(d)` the largest prime divisor of `d ≥ 2`, with `P⁺(1) = 0`.

Here `x` ranges over the reals and `d` over the positive integers `d ≤ x`. `P⁺(d)` is
`d.primeFactors.sup id` (which is `0` for `d = 1`, as in the source).

The source proposes no value. The value stated below (both limits equal `+∞`) comes from the
identity `f(x) = B(x) + 2 ∑_{√x < p ≤ x} B(x/p)`, where `B(y) = ∑_{n ≤ y} (-1)^{ω(n)}`, together
with a heuristic asymptotic `f(x) ≍ x / (log x)^3` with positive constant, and with numerics:
f(10^6) = -1102, f(10^7) = 92556, f(3·10^7) = 288952.
A disproof of this statement is also an answer to the question.
-/

namespace OMA.S_mo_281065

open Filter

/-- The largest prime divisor `P⁺(d)`, with `P⁺(1) = 0` (and `P⁺(0) = 0`). -/
def largestPrimeFactor (d : ℕ) : ℕ := d.primeFactors.sup id

/-- `f(x) = ∑_{d ≤ x, P⁺(d) ≤ √x} μ(d) τ(d) ⌊x/d⌋`. -/
noncomputable def f (x : ℝ) : ℤ :=
  ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d => (largestPrimeFactor d : ℝ) ≤ Real.sqrt x),
    ArithmeticFunction.moebius d * (d.divisors.card : ℤ) * ⌊x / (d : ℝ)⌋

/-- Both the limit inferior and the limit superior of `f(x)` as `x → ∞` are `+∞`. -/
theorem main :
    liminf (fun x : ℝ => ((f x : ℝ) : EReal)) atTop = ⊤ ∧
      limsup (fun x : ℝ => ((f x : ℝ) : EReal)) atTop = ⊤ := by
  sorry

end OMA.S_mo_281065
