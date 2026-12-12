import Mathlib

/-!
# Can all (inverse) trigonometric functions with periodic iterates be characterized?

Source: https://mathoverflow.net/questions/372240 (Max Lonysa Muller, 2020)
Credit: @waltcf

The question considers real functions `f` that are composites of trigonometric and inverse
trigonometric functions, writes `f^[n]` for the `n`-th functional iterate (`f^[1] = f`), and calls
`f` periodic if `f^[1+k] = f^[1]` for some positive integer `k`, the period being `k`. Examples
given there: `sin (arccos x) = √(1 - x²)` and `tan (arccot x) = 1/x`, both of period `2`. It then asks:

1. Can all periodic composites of trigonometric and inverse trigonometric functions be found?
2. What are their periods? Are there any examples of functions with periods greater than two?
3. Are there any periodic trigonometric functions that do not involve inverse trigonometric
   functions?

Question 1 asks for a classification and the source proposes no answer, so it has no single Lean
statement. We state question 2, the concrete yes/no part: `main` says that some composite has
period greater than two. A proof of `main` answers it yes, a proof of `¬ main` answers it no.

Formalization choices (the source leaves them implicit; the conventions are spelled out below):
* Functions are real functions of a real variable, as in all the examples of the source.
* The primitives are the six trigonometric functions and their six principal inverses, each on
  its natural domain: `tan` where `cos x ≠ 0`, `cot` where `sin x ≠ 0`, `sec` where `cos x ≠ 0`,
  `csc` where `sin x ≠ 0`, `arcsin` and `arccos` on `[-1, 1]`, `arcsec` and `arccsc` where
  `|x| ≥ 1`; `sin`, `cos`, `arctan`, `arccot` are defined everywhere. Principal values:
  `arccot x = π/2 - arctan x ∈ (0, π)`, `arcsec x = arccos (1/x)`, `arccsc x = arcsin (1/x)`.
  (The example `tan (arccot x) = 1/x` holds for `x ≠ 0` with either usual convention for `arccot`.)
  A composite `p₁ ∘ p₂ ∘ ⋯ ∘ pₙ` (with `n ≥ 1`) is a nonempty list of primitives, defined at `x`
  exactly when every step is defined. Partiality is modelled with `Option ℝ`.
* Domains: asked how iterability is ensured, the author answered in a comment that the function
  does not have to be globally defined, it can be iterable only on the subset of the domain where
  its iterate is defined. We read this as: `f` is periodic with period `k` when `f^[1+k] x = f x`
  for every `x` at which all iterates of `f` are defined (the set `iterDomain f`).
* As usual, the period of a periodic function is its least period. So `f` has a period greater
  than two exactly when it is periodic with some positive `k` but not with `k = 1` or `k = 2`.
  The trivial examples the source discards (such as `cos (arccos x) = x`) have period `1`, so they
  are excluded by this.
-/

namespace OMA.S_mo_372240

open Real

/-- The trigonometric functions and their principal inverses. -/
inductive Prim
  | sin | cos | tan | cot | sec | csc
  | arcsin | arccos | arctan | arccot | arcsec | arccsc
  deriving DecidableEq

/-- Each primitive as a partial real function: `none` outside its natural domain. -/
noncomputable def Prim.eval : Prim → ℝ → Option ℝ
  | .sin, x => some (Real.sin x)
  | .cos, x => some (Real.cos x)
  | .tan, x => if Real.cos x ≠ 0 then some (Real.sin x / Real.cos x) else none
  | .cot, x => if Real.sin x ≠ 0 then some (Real.cos x / Real.sin x) else none
  | .sec, x => if Real.cos x ≠ 0 then some (1 / Real.cos x) else none
  | .csc, x => if Real.sin x ≠ 0 then some (1 / Real.sin x) else none
  | .arcsin, x => if x ∈ Set.Icc (-1) 1 then some (Real.arcsin x) else none
  | .arccos, x => if x ∈ Set.Icc (-1) 1 then some (Real.arccos x) else none
  | .arctan, x => some (Real.arctan x)
  | .arccot, x => some (π / 2 - Real.arctan x)
  | .arcsec, x => if 1 ≤ |x| then some (Real.arccos (1 / x)) else none
  | .arccsc, x => if 1 ≤ |x| then some (Real.arcsin (1 / x)) else none

/-- The composite `p₁ ∘ p₂ ∘ ⋯ ∘ pₙ` of the list `[p₁, p₂, …, pₙ]`, as a partial function:
the innermost primitive `pₙ` is applied first. -/
noncomputable def comp : List Prim → ℝ → Option ℝ
  | [], x => some x
  | p :: ps, x => (comp ps x).bind p.eval

/-- The `n`-th functional iterate `f^[n]` of a partial function (`f^[0] = id`, `f^[1] = f`). -/
def iter (f : ℝ → Option ℝ) : ℕ → ℝ → Option ℝ
  | 0, x => some x
  | n + 1, x => (iter f n x).bind f

/-- The points at which every iterate of `f` is defined. -/
def iterDomain (f : ℝ → Option ℝ) : Set ℝ :=
  {x | ∀ n, (iter f n x).isSome}

/-- `f` is periodic with period `k` in the sense of the source: `f^[1+k] = f^[1]`, on the set
where `f` can be iterated. -/
def PeriodicWith (f : ℝ → Option ℝ) (k : ℕ) : Prop :=
  ∀ x ∈ iterDomain f, iter f (1 + k) x = iter f 1 x

/-- Question 2 of the source: there is a composite of trigonometric and inverse trigonometric
functions that is periodic with (least) period greater than two. -/
theorem main :
    ∃ ps : List Prim, ps ≠ [] ∧
      (∃ k : ℕ, 0 < k ∧ PeriodicWith (comp ps) k) ∧
      ¬ PeriodicWith (comp ps) 1 ∧ ¬ PeriodicWith (comp ps) 2 := by
  sorry

end OMA.S_mo_372240
