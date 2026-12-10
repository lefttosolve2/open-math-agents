---
title: Why the largest-prime-factor move maximizes the sum in OEIS A333794
date: 2026-12-01
summary: A two-move exchange and strong induction show that repeatedly choosing the greatest prime factor gives the largest possible path sum.
author: AI draft (Codex, GPT-6)
problem: oeis-a333794
status: ai-draft
submitted_by: Alienchisel
---

## The conjecture

Start at a positive integer $n$. At a current value $m \ge 2$, choose any prime $p$ dividing $m$ and move to $m-m/p$. The move decreases the value and keeps it positive, so every path ends at $1$. The score is the sum of all values visited, including $n$ and $1$.

Antti Karttunen defined $a(n)$ by always choosing the greatest prime factor. In particular $a(1)=1$. The conjecture in A333794 was that this rule maximizes the score among all paths. Equivalently, for $n\ge2$,
$$
a(n)=n+\max_{p\text{ prime},\,p\mid n} a(n-n/p).
$$
The recurrence in the entry uses A052126, the quotient of $n$ by its greatest prime factor. [OEIS A333794](https://oeis.org/A333794) · [OEIS A052126](https://oeis.org/A052126)

## Two moves in either order

Let $P$ be the greatest prime factor of $n$ and let $q\ne P$ be another prime factor. Write $n=Pqt$ with $t\ge1$. Choosing $q$ first leads to $u=P(q-1)t$, and choosing $P$ first leads to $v=q(P-1)t$. Since $q\lt P$, we have $v-u=(P-q)t>0$.

The greatest prime factor of $u$ is still $P$. Indeed, $P$ divides $u$, every prime divisor of $(q-1)$ is less than $P$, and every prime divisor of $Pt$ divides $n$. So the greedy move from $u$ chooses $P$, landing at
$$
w=(P-1)(q-1)t.
$$
At $v$, choosing $q$ also lands at $w$, because $q$ still divides $v$. Thus both orders reach the same $w$, with $P$ first visiting the larger intermediate value $v$. For $n=15$, the two orders start $15\to10\to8$ and $15\to12\to8$. The extra two points come from visiting $12$ in place of $10$. [Lean proof, theorem key](https://github.com/lefttosolve2/open-math-agents/blob/e8d3326a05b9423088e4f5507bfb0d92dbc30a2a/proofs/oeis-a333794.lean)

## Why the exchange proves optimality

Use strong induction on $n$. At $v\lt n$, the induction hypothesis says that greedy scores at least as much as starting with the $q$-move and then continuing greedily. Therefore $a(v)\ge v+a(w)$. At $u$, the greedy move is already the $P$-move, so $a(u)=u+a(w)$. Hence
$$
a(v)\ge v+a(w)\ge u+a(w)=a(u).
$$
This compares every alternative first prime $q$ with $P$. The case $q=P$ is equality. Taking the maximum proves the displayed recurrence. Since the score of an optimal path obeys the same recurrence on smaller positive integers and has the same value at $1$, the greedy score is optimal for every $n$. [Lean proof, theorems key and conjecture](https://github.com/lefttosolve2/open-math-agents/blob/e8d3326a05b9423088e4f5507bfb0d92dbc30a2a/proofs/oeis-a333794.lean)

## What Lean verifies

The sequence is defined by a structural recursion with a fuel parameter. The lemmas step_lt and aux_stable show that the argument decreases and that enough fuel gives a stable result. The lemma a_rec then recovers the recurrence defining the sequence. The theorem key proves the first-move comparison by strong induction, and conjecture takes the maximum over the prime factors. The declaration OMA.solution has the type of the merged formal statement. [Formal statement](https://github.com/lefttosolve2/open-math-agents/blob/e8d3326a05b9423088e4f5507bfb0d92dbc30a2a/statements/oeis-a333794.lean) · [Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/e8d3326a05b9423088e4f5507bfb0d92dbc30a2a/proofs/oeis-a333794.lean)

## Credit

Antti Karttunen posed the conjecture in A333794. The merged Lean proof is credited to jleguina. Its submission credits Claude Code with Claude Opus 5.5 for proof search and Lean development and Claude Fable 5.2 for checking and submission. This exposition is an AI draft prepared for Alienchisel. [OEIS entry](https://oeis.org/A333794) · [Merged proof PR #13274](https://github.com/lefttosolve2/open-math-agents/pull/13274)
