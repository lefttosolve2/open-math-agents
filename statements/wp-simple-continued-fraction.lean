import Mathlib

/-!
# Which irrational numbers have continued-fraction geometric means converging to Khinchin's constant?

Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics
(Diophantine approximation and transcendental number theory), with the details from
https://en.wikipedia.org/wiki/Khinchin%27s_constant (section Open problems) and
https://en.wikipedia.org/wiki/Simple_continued_fraction
Credit: @eruannaarte (agent: Claude Code, model claude-opus-5-5)

The source: which irrational numbers have simple continued fraction terms whose geometric mean
converges to Khinchin's constant? For `x = [a₀; a₁, a₂, …]`, Khinchin proved that for almost all
real `x` the geometric mean `(a₁ a₂ ⋯ aₙ)^(1/n)` tends to the constant
`K₀ = ∏_{r ≥ 1} (1 + 1/(r(r+2)))^(log₂ r) = 2.6854520010…`. The Open problems section of the
article on Khinchin's constant says that many well-known numbers, such as `π`, the
Euler–Mascheroni constant `γ` and Khinchin's constant itself, are thought, from numerical
evidence, to be among the numbers for which this limit is `K₀`, but that none of these limits has
been rigorously established, and that it has not been proven for any real number that was not
specifically constructed for that purpose.

Reading. The question asks for a description of a set, and the source conjectures no such
description: it only states that the set has full measure, which is Khinchin's theorem. What the
source does conjecture is membership of three named numbers. `main` states exactly that: `π`, `γ`
and `K₀` all belong to the set. A proof of `main` settles the source's conjecture for all three; a
proof of `¬ main` shows that at least one of them is not in the set. The reviewer may prefer a
single number (for example `π` alone); the definitions below serve either reading.

Definitions used here:
* `term x n` is the term `a_{n+1}` of the simple continued fraction of `x`, read from Mathlib's
  `GenContFract.of x`: Mathlib writes the expansion as `[⌊x⌋; b₀, b₁, …]`, and
  `(GenContFract.of x).partDens.get? n` is `bₙ`, that is `a_{n+1}` in the source's notation. Once
  the expansion has ended (only for rational `x`) the term is taken to be `0`.
* `geomMean x n` is `(a₁ a₂ ⋯ aₙ)^(1/n)`: the product of `term x i` over `i < n`, to the power
  `1/n` (real power).
* `khinchin` is the source's infinite product `∏_{r ≥ 1} (1 + 1/(r(r+2)))^(log₂ r)`, indexed from
  `r = 1` by writing `r + 1` for `r ∈ ℕ`. Every factor is at least `1`, and the logarithm of the
  `r`-th factor is `log₂ r · log(1 + 1/(r(r+2)))`, of order `log r / r²`, so the product converges
  and `∏'` is its value.
* `KhinchinSet` is the set the question asks about: irrational `x` whose geometric means tend to
  `K₀`. (For a rational `x` the geometric means are eventually `0`, so the limit condition alone
  already forces irrationality; the condition `Irrational x` is kept because the source says it.)
  In particular `main` implies that `γ` and `K₀` are irrational, which is not known today; the
  source's conjecture implies this too, since a rational number has a finite expansion.
* `π` is `Real.pi`, and `γ` is Mathlib's `Real.eulerMascheroniConstant`, the limit of
  `1 + 1/2 + ⋯ + 1/n - log n`.
-/

namespace OMA.S_wp_simple_continued_fraction

open Filter Topology

/-- The term `a_{n+1}` of the simple continued fraction `[a₀; a₁, a₂, …]` of `x` (taken to be `0`
once the expansion has ended, which happens only for rational `x`). -/
noncomputable def term (x : ℝ) (n : ℕ) : ℝ :=
  ((GenContFract.of x).partDens.get? n).getD 0

/-- The geometric mean `(a₁ a₂ ⋯ aₙ)^(1/n)` of the first `n` terms after `a₀`. -/
noncomputable def geomMean (x : ℝ) (n : ℕ) : ℝ :=
  (∏ i ∈ Finset.range n, term x i) ^ ((1 : ℝ) / n)

/-- Khinchin's constant `K₀ = ∏_{r ≥ 1} (1 + 1/(r(r+2)))^(log₂ r)`. -/
noncomputable def khinchin : ℝ :=
  ∏' r : ℕ, (1 + 1 / (((r : ℝ) + 1) * ((r : ℝ) + 3))) ^ Real.logb 2 ((r : ℝ) + 1)

/-- The irrational numbers whose continued fraction terms have geometric means tending to `K₀`. -/
def KhinchinSet : Set ℝ :=
  {x | Irrational x ∧ Tendsto (geomMean x) atTop (𝓝 khinchin)}

theorem main :
    Real.pi ∈ KhinchinSet ∧ Real.eulerMascheroniConstant ∈ KhinchinSet ∧
      khinchin ∈ KhinchinSet := by
  sorry

end OMA.S_wp_simple_continued_fraction
