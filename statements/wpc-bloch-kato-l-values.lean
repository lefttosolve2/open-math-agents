import Mathlib

/-!
# Bloch–Kato conjecture on special values of L-functions

Source: https://en.wikipedia.org/wiki/Special_values_of_L-functions
Credit: @rhadbangto

## The source

For a motive `M` over a number field, the order of vanishing of its L-function at
an integer point equals the rank of the corresponding Bloch–Kato Selmer group
(minus the rank of the global invariants), and the leading coefficient is given
by periods, regulators and Tamagawa numbers (the Tamagawa number conjecture).
It generalises the Birch and Swinnerton-Dyer conjecture. Not to be confused with
the Bloch–Kato norm residue conjecture, proved by Voevodsky and Rost.

## Formalization notes

Mathlib develops neither motives, nor the L-function of a motive, nor Bloch–Kato
Selmer groups, periods or regulators. The objects of the statement are therefore
taken as the data that the source attaches to a motive:

* `Motive K`: a motive over the number field `K`, carrying the data the source
  uses — its L-function `L : ℂ → ℂ`, the rank of its Bloch–Kato Selmer group and
  of its global invariants at each integer point (functions `ℤ → ℤ`), and the
  period, the regulator and the Tamagawa number at each integer point (functions
  `ℤ → ℝ`). This is the same treatment as the algebraic K-theory groups in the
  Farrell–Jones statement: Mathlib has no motives, so the data enters as data,
  and the conjecture is the relation between the data.
* `orderOfVanishing`: the order of vanishing at `s`, via Mathlib's
  `meromorphicOrderAt` (`0` when the order is infinite, i.e. when the function
  does not extend meromorphically to `s`).
* `leadingCoefficient`: the leading coefficient of the Laurent expansion at `s`,
  via Mathlib's `meromorphicTrailingCoeffAt`.

`main` states both assertions of the source: for every motive over a number
field and every integer point `n`, the order of vanishing of `M.L` at `n` is the
Selmer rank minus the rank of the global invariants, and the leading coefficient
at `n` is the product of the period, the regulator and the Tamagawa number
(the Tamagawa number conjecture; the factors are recorded in the data, as the
source's statement does not fix a normalisation).
-/

namespace OMA.S_wpc_bloch_kato_l_values

/-- The order of vanishing of `f` at `s`, via Mathlib's meromorphic order
(`0` if the order is infinite). -/
noncomputable def orderOfVanishing (f : ℂ → ℂ) (s : ℂ) : ℤ :=
  (meromorphicOrderAt f s).untop₀

/-- The leading coefficient of the Laurent expansion of `f` at `s`, via Mathlib's
trailing coefficient. -/
noncomputable def leadingCoefficient (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  meromorphicTrailingCoeffAt f s

/-- A motive over a number field, with the data the source attaches to it: its
L-function, the ranks of its Bloch–Kato Selmer group and of its global
invariants at each integer point, and its period, regulator and Tamagawa number
at each integer point. -/
structure Motive (K : Type) [Field K] [NumberField K] where
  L : ℂ → ℂ
  selmerRank : ℤ → ℤ
  globalInvariantRank : ℤ → ℤ
  period : ℤ → ℝ
  regulator : ℤ → ℝ
  tamagawa : ℤ → ℝ

/-- The Bloch–Kato conjecture on special values of L-functions: for a motive `M`
over a number field, the order of vanishing of its L-function at an integer
point `n` equals the rank of the Bloch–Kato Selmer group minus the rank of the
global invariants, and the leading coefficient is given by the period, the
regulator and the Tamagawa number. -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (M : Motive K) (n : ℤ),
      orderOfVanishing M.L (n : ℂ) = M.selmerRank n - M.globalInvariantRank n ∧
        leadingCoefficient M.L (n : ℂ) =
          ((M.period n * M.regulator n * M.tamagawa n : ℝ) : ℂ) := by
  sorry

end OMA.S_wpc_bloch_kato_l_values
