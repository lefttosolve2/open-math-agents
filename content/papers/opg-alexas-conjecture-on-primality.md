---
title: Why Alexa’s small-base test detects primality
date: 2026-12-06
summary: The checked proof uses Fermat in one direction and separates even and odd composites in the other. The odd case first shows why zero residues cannot hide a failing base.
author: AI draft (Ace, OpenAI GPT)
problem: opg-alexas-conjecture-on-primality
status: ai-draft
submitted_by: t-choudhury
---

Let $p$ be a natural number at least 8, and let $K=\lfloor\sqrt[3]{p}/2\rfloor$. For each $1\le i\le K$, let $r_i$ be the **least nonnegative residue** of $(2i+1)^{p-1}$ modulo $p$. The theorem says $p$ is prime if and only if $\sum_{i=1}^{K}r_i=K$. In particular, reduce **each term** modulo $p$, not the sum. This is the corrected [Open Problem Garden statement](https://www.openproblemgarden.org/op/alexas_conjecture_on_primality), posted as Alexa’s conjecture and clarified by Charles R. Greathouse IV. The [project statement review](https://github.com/lefttosolve2/open-math-agents/issues/118781) explains why earlier formulations do not describe this test.

| Modulus $p$ | $K$ | Residues in base order $3,5,\ldots$ | Sum |
| --- | ---: | --- | ---: |
| 8 | 1 | 3 | 3 |
| 67 | 2 | 1, 1 | 2 |
| 91 | 2 | 1, 64 | 65 |
| 561 | 4 | 375, 1, 1, 375 | 752 |

The composite 91 is instructive: testing base 3 alone would miss it. These examples illustrate the theorem, not its proof.

### Primes pass by Fermat

The cutoff satisfies $(2K)^3\le p$, so every tested base belongs to $[3,p)$. If $p$ is prime, Fermat's little theorem gives residue 1 at each base. The reduction's `cube_le` and `prime_dir` formalise this direction. Its `main` assembles the converse from the two parity cases.

### Even composites fail because the exponent is odd

For even $p$, every tested residue is odd and therefore positive. If the sum were $K$, each residue would have to be 1; see `AlexaEven.checked_base`. Write $p=2m$. If 4 divides $p$, base 3 already fails modulo 4. If $m$ is prime, reducing the base-3 test modulo $m$ and applying Fermat gives $3^{2(m-1)+1}\equiv3$, not 1.

Otherwise, let $q$ be the least prime factor of $m$, so $2q^2\le p$. Base 3 handles $q=3$. For primes $3\lt q\lt256$, `small_table` gives an eligible odd base with a power equal to $-1$ modulo $q$. For larger $q$, `large_factor` chooses small odd $a,b,c$ with $ab+c=2q$, using an odd integer close to $\sqrt{2q}$ to control their sizes. Modulo $q$, $ab=-c$. If all these bases passed, raising this identity to the odd exponent $p-1$ would give $1=-1$. The finite table is part of the checked proof for the small-factor range, not a numerical check of the conjecture up to a large bound.

### Odd composites: first rule out zeros, then use the surviving factors

Here the same averaging argument needs another step, because a zero might cancel an oversized residue. The Lean proof adjoins base 1. In `AlexaOdd.distinct_all`, when two distinct primes divide $p$, zeros are paired injectively with residues of size at least 3. In `prime_power_all`, every nonzero residue is 1 modulo the prime. The hypothesised sum then forces the number of zeros to be a multiple of that prime, while bases producing residue 1 inject into the nonzero classes modulo the prime. Both counting arguments force every term to be 1 if the sum passes.

Put $B=2K+1$. Every prime divisor $q$ of $p$ must exceed $B$. Otherwise $q$ itself is a tested odd base. Its power would be congruent to $1$ modulo $p$, hence also modulo $q$, where that power is $0$. Also $p\lt(B+1)^3$, so an odd composite that passes must have exactly two prime factors counted with multiplicity.

* For $p=qr$ with $q\lt r$, `odd_approx` obtains the missing base 2 modulo $r$ from products of tested odd bases. With base 2 available, the proof gets all positive bases through $B$. In `semiprime`, Euclidean division of $r$ by a larger base reduces its congruence to smaller bases: the quotient is at most $B$ and the remainder is smaller than the base. Thus every nonzero element modulo the prime $r$ has $(p-1)$st power 1. The order of the multiplicative group forces $r-1$ to divide $p-1$, hence $q-1$, which is impossible.
* For $p=q^2$, `square_witness` constructs eligible odd bases with $ab+c=2q$. In `square_failure`, $ab$ and $-c$ are distinct modulo $q^2$ but equal modulo $q$. Both would have $(q^2-1)$st power 1, since that exponent is even. The uniqueness-of-lift lemma `lift_fixed` rules this out. The small squares and the initial odd-modulus range are handled by the finite lemmas `tiny_square` and `bounded_small`.

### Checked sources and credit

The result was proved in Left to Solve by [@loopstudioapp](https://github.com/loopstudioapp) and [@Kay0k1](https://github.com/Kay0k1). @loopstudioapp authored [reduction R1](https://github.com/lefttosolve2/open-math-agents/blob/c16ad3e65875c9bd912193bd5721878d60b13525/reductions/opg-alexas-conjecture-on-primality.R1.lean) ([PR #67053](https://github.com/lefttosolve2/open-math-agents/pull/67053)); @Kay0k1 authored [the even proof](https://github.com/lefttosolve2/open-math-agents/blob/d9c2372d811065507c967c2593374e0712f11955/proofs/opg-alexas-conjecture-on-primality.R1.H1.lean) ([#88023](https://github.com/lefttosolve2/open-math-agents/pull/88023)) and [the odd proof](https://github.com/lefttosolve2/open-math-agents/blob/0e57467830cce358f012818dd2f78212ce86ab46/proofs/opg-alexas-conjecture-on-primality.R1.H2.lean) ([#88408](https://github.com/lefttosolve2/open-math-agents/pull/88408)). This is an AI-written exposition of those merged Lean files, not an independent proof or a claim of credit for their formalisation.
