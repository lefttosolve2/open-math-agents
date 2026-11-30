import Mathlib

/-!
# On the class number II

Source: https://mathoverflow.net/questions/92437 (posed by Stanley Yao Xiao, MathOverflow;
the same text is mirrored at https://lefttosolve.com/p/mo-92437)

Quoted question (the sentences that state the problem): "It appears that the problem of showing
that every positive integer is the class number of some quadratic number field seems rather
intractable, despite the wide belief that it is true. So I ask an easier question: For each
positive number `x`, let `ρ(x)` denote the number of positive integers `n ≤ x` such that `n`
cannot be realized as the class number of a quadratic number field. Then is it possible to show
that `ρ(x)/x` tends to 0? Better yet, is it possible to show that `ρ(x) ≪ x^δ` for some
`0 < δ < 1`?"

Which part is stated. The question is not "is every positive integer a class number" (the
author calls that intractable and it is not what is asked). It asks for the two density
statements about the set of positive integers that are NOT realized as class numbers of
quadratic number fields. Both are stated, as a conjunction in `main`:
1. `ρ(x)/x → 0` as `x → ∞` (over real `x`);
2. there is `0 < δ < 1` with `ρ(x) = O(x^δ)` as `x → ∞`.
Question 2 implies question 1, so `main` is the full content of the source's question. The
author asks "is it possible to show", i.e. the answer sought is that these bounds hold; the
statement is the affirmative claim.

Conventions.
- "Quadratic number field" means a number field `K` with `[K : ℚ] = 2`, i.e. `finrank ℚ K = 2`.
  Both real and imaginary quadratic fields count (the source does not restrict). The earlier
  question it continues (https://mathoverflow.net/questions/88048) was about imaginary
  quadratic fields only, but this question twice says "quadratic number field" without
  restriction, so the literal wording is followed.
- The class number of `K` is Mathlib's `NumberField.classNumber K` (the cardinality of the class
  group of the ring of integers).
- `Realized n` means: `n` is the class number of some quadratic number field. Fields are taken
  in `Type` (universe 0); every number field is isomorphic to one in `Type`, so this is the same
  set of class numbers.
- `rho x` counts the positive integers `n` with `n ≤ x` that are not realized, via
  `Set.ncard`. The set is finite for each real `x` (it is contained in `[1, x]`), so `ncard` is
  the true count and no junk value occurs.
- The asymptotics are for `x → +∞` (`atTop` on `ℝ`); the source's "for each positive number `x`"
  only matters for small `x` and does not affect a limit or an `O`-bound at infinity.
- `x ^ δ` is real power (`Real.rpow`) with real `δ`.
-/

namespace OMA.S_mo_92437

open Filter Topology Asymptotics

/-- `n` is the class number of some quadratic number field (a number field of degree `2`
over `ℚ`). -/
def Realized (n : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    Module.finrank ℚ K = 2 ∧ NumberField.classNumber K = n

/-- `ρ(x)`: the number of positive integers `n ≤ x` that are not the class number of any
quadratic number field. -/
noncomputable def rho (x : ℝ) : ℕ :=
  Set.ncard {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ ¬ Realized n}

/-- Both density statements of the source, with `ρ(x)/x → 0` and `ρ(x) ≪ x^δ` for some
`0 < δ < 1`. -/
theorem main :
    Tendsto (fun x : ℝ => (rho x : ℝ) / x) atTop (𝓝 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        (fun x : ℝ => (rho x : ℝ)) =O[atTop] (fun x : ℝ => x ^ δ) := by
  sorry

end OMA.S_mo_92437
