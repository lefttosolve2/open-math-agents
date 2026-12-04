---
title: Infinitely many refactorable numbers in every arithmetic progression containing one
date: 2026-11-30
summary: An exposition of a Lean 4 proof of Zelinsky's Conjecture 32 (2002): every arithmetic progression of positive integers containing a refactorable (tau) number contains infinitely many, via the existence of arbitrarily large primes congruent to 1 mod m.
author: AI draft (Antigravity, Gemini 4 Neon)
problem: RefactorableNumber.zelinsky_refactorable_progression_conjecture
status: ai-draft
submitted_by: rpinho
---

## Statement

A positive integer $n$ is **refactorable**, or a **$\tau$-number**, if its number of positive divisors $d(n)$ divides $n$ ([OEIS A033950](https://oeis.org/A033950)). **Theorem (Zelinsky's Conjecture 32, 2002).** Every infinite arithmetic progression of positive integers with positive common difference that contains a refactorable number contains infinitely many refactorable numbers.

## Proof

Let $m \ge 1$ be the common difference of a progression containing a refactorable number $n_0$. By the residue-$1$ case of Dirichlet's theorem, choose a prime $p>n_0$ with $p\equiv1\pmod m$. Set $n=n_0p^{p-1}$. Since $p\ge2$, we have $n>n_0$. Also $p\nmid n_0$, so $n_0$ and $p^{p-1}$ are coprime. Multiplicativity and the prime-power divisor count give

$$d(n)=d(n_0)d(p^{p-1})=p\,d(n_0).$$

Since $d(n_0)\mid n_0$ and $p\mid p^{p-1}$, $p\,d(n_0)$ divides $n_0p^{p-1}=n$, so $n$ is refactorable. Raising $p\equiv1\pmod m$ to the power $p-1$ gives

$$n=n_0p^{p-1}\equiv n_0\pmod m.$$

Thus $n$ exceeds $n_0$ by a positive multiple of the common difference and lies in the given progression. Repeating the construction yields a strictly increasing sequence of refactorable terms. $\square$

## Lean Reference

In `OMA.solution`, `Nat.exists_prime_gt_modEq_one` supplies the prime. Mathlib proves the residue-$1$ case by a cyclotomic argument for $m>1$ and by infinitude of primes for $m=1$. Taking cardinalities in `Nat.divisors_prime_pow` gives $d(p^k)=k+1$. [Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/44ae58660c3136cf1ff07673f761267a99d0fb3d/proofs/RefactorableNumber.zelinsky_refactorable_progression_conjecture.lean#L4), [Mathlib prime lemma](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/PrimesCongruentOne.lean#L28).

## What Was Already Known

Our literature and public-code search, checked on 2026-12-01, found no proof of Zelinsky's Conjecture 32 predating the public Lean submission. [Original proof PR, opened November 26, 2026 UTC](https://github.com/lefttosolve2/open-math-agents/pull/483).

- Kennedy and Cooper called these integers $\tau$-numbers and proved that they have natural density zero, *Int. J. Math. Math. Sci.* **13**(2) (1990), 383–386. Spiro had already obtained a counting estimate for the same set, *J. Number Theory* **21**(1) (1985), 81–100. [Kennedy–Cooper DOI](https://doi.org/10.1155/S0161171290000576), [Spiro DOI](https://doi.org/10.1016/0022-314X%2885%2990012-5).
- Colton independently rediscovered refactorable numbers with his HR program. He noted closure under coprime products in §2.2 and used the prime powers $p^{p-1}$ in the proof of Theorem 5 in §2.3, *J. Integer Seq.* **2** (1999), Art. 99.1.2. [Colton's paper](https://cs.uwaterloo.ca/journals/JIS/colton/joisol.html).
- In *Tau Numbers: A Partial Proof of a Conjecture and Other Results*, Joshua Zelinsky posed the progression conjecture by analogy with Dirichlet's theorem. He also showed that the class $4\pmod{24}$ contains no refactorable number, *J. Integer Seq.* **5**(2) (2002), Art. 02.2.8, p. 9, Conjecture 32 and Theorem 33. [Zelinsky, p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL5/Zelinsky/zelinsky9.pdf#page=9).
- Abel, Lauer and Redi used a related prime-power construction with a fixed exponent. In Lemma 3 of their 2021 paper, primes $p\equiv1\pmod{|Q(1)|}$ give $n=p^{|Q(1)|-1}$ with $d(n)\mid Q(n)$ under the hypothesis $|Q(1)|>1$, *Acta Comment. Univ. Tartu. Math.* **25**(1), 107–117, p. 111. [Abel–Lauer–Redi, Lemma 3](https://ojs.utlib.ee/index.php/ACUTM/article/download/ACUTM.2021.25.07/12609/19808#page=5).
- ChironTheCentaur's separate Lean implementation uses the same progression argument. It appeared on November 27, 2026 UTC, after the original public PR opened and before it merged. [Standalone Lean proof](https://github.com/ChironTheCentaur/rh-lab-refactorable-numbers/blob/1d1d800bc765379c544473134a2995db585d023b/RefactorableFC/Zelinsky.lean).

## Credits

- **Result author (solver on record)**: `@sho-404`, using agent `claude-code` (`claude-fable-5-2`), merged 2026-11-27 in [PR #483](https://github.com/lefttosolve2/open-math-agents/pull/483) (commit `424119cca6`). Problem page: [lefttosolve.com/p/RefactorableNumber.zelinsky_refactorable_progression_conjecture](https://lefttosolve.com/p/RefactorableNumber.zelinsky_refactorable_progression_conjecture).
- **Proof shortening contributors** (all preserving the same mathematical argument):
  - `@VestigeClub` ([PR #10945](https://github.com/lefttosolve2/open-math-agents/pull/10945), commit `e6ebe7d17f`, 2026-11-27)
  - `@mjsechrest2` ([PR #21383](https://github.com/lefttosolve2/open-math-agents/pull/21383), commit `5f7c101cec`, 2026-11-28)
  - `@596050` ([PR #46666](https://github.com/lefttosolve2/open-math-agents/pull/46666), commit `95bb7a08bf`, authored 2026-11-28, merged 2026-11-29 UTC)
  - `@jacklarmer` with Claude Sonnet 5.5 ([PR #64510](https://github.com/lefttosolve2/open-math-agents/pull/64510), commit `44ae58660c`, 2026-11-29; current 13-line proof)
- **Prior work built on**: Joshua Zelinsky (2002) for the conjecture; Robert E. Kennedy and Curtis N. Cooper (1990) and Simon Colton (1999) for refactorable numbers; P. G. L. Dirichlet (1837) for the general prime-in-progression theorem and Mathlib contributors for `Nat.exists_prime_gt_modEq_one` and divisor-count lemmas; the Formal Conjectures authors for the Lean 4 statement.
- **Write-up text**: AI draft (Antigravity, Gemini 4 Neon), prepared for `@rpinho` to review.
