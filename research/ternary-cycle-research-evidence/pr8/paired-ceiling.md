# All-expanding ternary orbits as partial ceiling iterations

December 10, 2026

Ilakkuvaselvi Manoharan · Independent Researcher, Naperville, Illinois, USA · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

On the expanding branches of the [ternary seven-cycle map](https://sci-layer.vercel.app/articles/collatz-curvature-and-ternary-seven-cycle), set $x=n+1$. A step from $x$ to $y$ then satisfies $3y=4x+7e$ for a bit $e$. Conversely, such an equation for integer $x\ge2$ forces the correct residue and determines its expanding successor. Every valid step preserves $x\ge2$ and increases $x$.

Modulo seven the equation gives $y\equiv -x$, so every two steps preserve the starting residue $c\in\{0,\ldots,6\}$. Write the even-indexed states as $7z+c$. Composing two steps gives $9w=16z+c+4e_0+3e_1$. The four possible corrections are $0,3,4,7$. Conversely, each such correction specifies its two bits uniquely. Reducing the two-step equation modulo three makes $4(7z+c)+7e_0$ divisible by three, giving the integer intermediate state and hence both original expanding steps.

Thus each class $c$ has the partial update $z\mapsto\lceil(16z+c)/9\rceil$, permitted exactly when $(-(16z+c))\bmod9\in\{0,3,4,7\}$. The ceiling is forced because the corrections lie between zero and eight. An infinite orbit of this partial update from $7z+c\ge2$ is equivalent to an all-expanding ternary orbit in the class. The two-step update stays in the same class, and the intermediate ordinary state is reconstructed above at each step.

In class $c=0$ a sharper one-step description holds. Scaling $x=7z$ gives $z\mapsto\lceil4z/3\rceil$, permitted exactly for $z\equiv0,2\pmod3$. Thus deleting the higher-complexity counterexamples in the full ternary map would, in particular, resolve the $p=4$, $q=3$, $S=\{0,2\}$ instance of Question 3.15 in [Andrieu, Eliahou and Vivion, *A Normality Conjecture on Rational Base Number Systems*](https://arxiv.org/abs/2510.11723). Their conditional result depends on their rational-base normality conjecture. The connection here is an exact equivalence for this residue class, with initial seeds $n=7z-1$ for positive $z$. A nonterminating positive orbit necessarily has a non-eventually-periodic itinerary by the earlier repeated-block argument.

The case $p/q=4/3$ with allowed residues $\{0,2\}$ is the specific problem of Dubickas and Mossinghoff, *Lower bounds for Z-numbers*, Math. Comp. 78 (2009), §1. The reduction covers high-complexity words and leaves termination open. Classical Collatz is a separate target. [Original paper](https://doi.org/10.1090/S0025-5718-09-02211-X) · [Earlier complexity bound](https://github.com/ilakkmanoharan/LemmaPilot/pull/8) · [Left to Solve ternary proposal](https://github.com/lefttosolve2/open-math-agents/pull/241198)

## Reproduction

Run `lean TernaryPairedCeiling.lean` with Lean 4.33.1. Codespaces verified the one-step residue flip, the two-step ceiling equivalence, and the one-step scaling equivalence. Each printed dependency list contains only `propext` and `Quot.sound`. The orbit-level consequence follows by repeating the exact transitions.
