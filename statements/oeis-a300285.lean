import Mathlib

/-!
# A300285: solutions of `φ(x) = φ(x + 1)` below `10ⁿ`

Source: https://oeis.org/A300285
Credit: @Maticfu

`a(n)` counts the `x < 10^n` with `φ(x) = φ(x + 1)` (`φ` the Euler totient), i.e. the members of
A001274 below `10^n`. The entry records Thomas Ordowski's conjecture (A001274) that
`a(n) ~ 10^(C n / 3)` with `C = 9/π² = 0.911891...`; the entry notes that numerically `C` seems
closer to `0.93`.

`main` is that conjecture in ratio form: `a(n) / 10^(C n / 3) → 1`.
-/

namespace OMA.S_oeis_a300285

open Filter Topology

/-- `a n`: the number of `x < 10^n` such that `φ x = φ (x + 1)` (OEIS A300285). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter fun x => Nat.totient x = Nat.totient (x + 1)).card

/-- `C = 9/π² = 0.911891...`, the exponent constant of the conjecture. -/
noncomputable def C : ℝ := 9 / Real.pi ^ 2

/-- Ordowski's conjecture: `a(n) ~ 10^(C n / 3)` with `C = 9/π²`. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / (10 : ℝ) ^ (C * n / 3)) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a300285
