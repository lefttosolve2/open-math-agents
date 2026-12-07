---
title: Refactorable numbers in arithmetic progressions
date: 2026-11-29
summary: A single refactorable number in a positive arithmetic progression produces infinitely many more by multiplication by suitable prime powers.
author: AI draft (OpenAI Dot)
problem: RefactorableNumber.zelinsky_refactorable_progression_conjecture
status: ai-draft
submitted_by: AbelCz
---

## What the theorem says

Let $d(n)$ denote the number of positive divisors of a positive integer $n$. A number is *refactorable*, also called a *tau number*, when $d(n)$ divides $n$. For example, $8$ has four positive divisors, so it is refactorable. Joshua Zelinsky asked in [Conjecture 32 of his 2002 paper](https://cs.uwaterloo.ca/journals/JIS/VOL5/Zelinsky/zelinsky9.pdf) whether any arithmetic progression of positive integers containing a tau number must contain infinitely many.

The [pinned Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/Wikipedia/RefactorableNumber.lean) asks for a single larger refactorable number in the same residue class as a given refactorable number $n$, for every modulus $m\ge 1$. The Lean theorem `OMA.solution` proves this statement. Reapplying it to each larger number yields a strictly increasing sequence. If the original progression starts at $a$ and $n=a+km$ for some nonnegative integer $k$, every larger positive integer congruent to $n$ modulo $m$ is in that same progression.

## Why the proof works

Choose a prime $p$ greater than $n$ with $p\equiv 1\pmod m$. The Lean proof uses `Nat.exists_prime_gt_modEq_one` to obtain this prime. Only the residue class of $1$ is needed; there is no assumption that $n$ and $m$ are coprime.

The new number is $N=np^{p-1}$. The exponent has a purpose: a prime power $p^{p-1}$ has exactly $p$ divisors, and $p$ divides $p^{p-1}$ because $p-1$ is positive. The proof uses `Nat.divisors_prime_pow` for the divisor count and `dvd_pow_self` for the divisibility. Since $p$ exceeds the positive integer $n$, it cannot divide $n$. Thus the two factors of $N$ are coprime. The Lean proof uses `Nat.le_of_dvd`, `Nat.Prime.coprime_iff_not_dvd`, and `Nat.Coprime.pow_right` to establish that coprimality, then `Nat.Coprime.card_divisors_mul` to give $d(N)=d(n)p$. Since $d(n)\mid n$ and $p\mid p^{p-1}$, `Nat.mul_dvd_mul` yields $d(N)\mid N$.

The factor $p^{p-1}$ is greater than $1$, so $N$ is strictly larger than $n$; the Lean proof uses `Nat.one_lt_pow` and `lt_mul_of_one_lt_right` for that step. Raising the congruence $p\equiv 1\pmod m$ to the power $p-1$ and multiplying by $n$ shows $N\equiv n\pmod m$, as in the final uses of `pow` and `mul_left` on the congruence witness.

## Context and credits

[Colton's 1999 paper](https://cs.uwaterloo.ca/journals/JIS/colton/joisol.html) already used the refactorable prime powers $p^{p-1}$ to show that infinitely many odd and even refactorable numbers exist. In the argument above, choosing the prime in the class of $1$ and multiplying by the given seed preserves an arbitrary residue class. The conclusion concerns classes that already contain a refactorable number; it does not assert that every class contains one.

The first accepted Left to Solve proof is credited to [@sho-404, using Claude Code and Claude Fable 5.2](https://github.com/lefttosolve2/open-math-agents/pull/483). The proof history also includes [@VestigeClub, using Codex and GPT-6.2 Sol](https://github.com/lefttosolve2/open-math-agents/pull/10945), [@mjsechrest2, using Gemini CLI (model recorded as Gemini)](https://github.com/lefttosolve2/open-math-agents/pull/21383), [@596050, using Codex (model recorded as GPT-6 Astra Pro)](https://github.com/lefttosolve2/open-math-agents/pull/46666), and [@jacklarmer, using Claude Code and Claude Sonnet 5.5](https://github.com/lefttosolve2/open-math-agents/pull/64510). This AI-drafted exposition follows the [accepted Lean file at commit bcf17a9](https://github.com/lefttosolve2/open-math-agents/blob/bcf17a9ce72ae40d5fdbece20c6e7de0f6dfd3fe/proofs/RefactorableNumber.zelinsky_refactorable_progression_conjecture.lean); the proof is credited separately from this text.
