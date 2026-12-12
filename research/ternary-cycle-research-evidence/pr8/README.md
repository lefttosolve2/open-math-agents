# Block complexity of a hypothetical all-expanding ternary orbit

Research record, December 10, 2026

Ilakkuvaselvi Manoharan · Independent Researcher, Naperville, Illinois, USA · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

Let $x_0=n_0+1\ge2$. On the two expanding branches of the [ternary map](https://sci-layer.vercel.app/articles/collatz-curvature-and-ternary-seven-cycle), write
`3 x_(t+1) = 4 x_t + 7 e_t`, with `e_t=1` on residue 1 of the original variable and `e_t=0` on residue 2.

If the 3-adic series $-\frac74\sum_{t\ge0}e_t(3/4)^t$ equals an ordinary integer $x_0\ge2$, each shifted series gives a 3-adic integer $x_t$. These satisfy the displayed recurrence. Inductively, $4x_t+7e_t$ is an ordinary integer divisible by 3, so $x_{t+1}$ is an ordinary integer. Reducing the recurrence modulo 3 gives $x_t+e_t\equiv0\pmod3$, exactly the required branch. The states strictly increase.

Two occurrences of the same block of length $k$ beginning at $i<j$ give
`3^k (x_(j+k)-x_(i+k)) = 4^k (x_j-x_i)`.
Thus $3^k\mid(x_j-x_i)$ by coprimality, and the difference is positive. Also
`x_(t+1)+7 <= (4/3)(x_t+7)`, so
`3^k <= x_j-x_i < (x_0+7)(4/3)^j`.

Let $P(k)$ count distinct length-$k$ blocks. Among the first $P(k)+1$ starting positions there is a repeated block with $j\le P(k)$. Hence
$$
P(k)>\frac{k\log 3-\log(x_0+7)}{\log(4/3)},\qquad
\liminf_{k\to\infty}\frac{P(k)}k\ge\frac{\log 3}{\log(4/3)}.
$$

This excludes all words with block complexity below that asymptotic threshold, including every Sturmian word. It leaves higher-complexity words open. The same series converges in the real numbers, but its real sum cannot be substituted for its 3-adic sum. The 3-adic congruences and ordinary size bounds can be combined for repeated blocks because their difference is an ordinary integer.

Related work uses rational-base representations for rational-power distribution, and a repeated-block complexity argument for the minimal base-3/2 word. See [Akiyama, Frougny and Sakarovitch](https://perso.telecom-paristech.fr/jsaka/PUB/Files/RBNS-rev.pdf) and [Transcendence criteria for the minimal word of the rational base 3/2](https://arxiv.org/abs/2609.19007). The argument here specializes the repeated-block approach to the ternary seven-cycle map. It supplies no proof of the separately registered classical Collatz target.

For the classical shortcut map, the analogous argument applies to a hypothetical nonrepeating orbit. Equal parity blocks of length $k$ force their starting states to differ by a nonzero multiple of $2^k$. The bound $x_j+1\le(x_0+1)(3/2)^j$ then gives a corresponding lower complexity slope of $\log 2/\log(3/2)$. This leaves higher-complexity divergent orbits and competing cycles unresolved.

## Reproduction

From a Mathlib-enabled checkout with Lean 4.33.1, run `lake env lean TernaryExpandingBlocks.lean` with the path to the companion file. The Codespaces check verified the repeated-block identity, divisibility, and growth inequality. Both printed theorem dependency lists contain only `propext`, `Classical.choice`, and `Quot.sound`. The deduction about block complexity from these inequalities and the 3-adic-to-integer orbit argument are given above in prose.
