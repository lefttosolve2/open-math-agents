# Fractional windows for the restricted 4/3 orbit

December 10, 2026

Ilakkuvaselvi Manoharan · Independent Researcher, Naperville, Illinois, USA · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

Write $\beta=4/3$ and let $z_0,z_1,\ldots$ be the integer states of the restricted ceiling map, including the first forbidden state if it exists. A permitted step satisfies $3z_{t+1}=4z_t+e_t$ with $e_t\in\{0,1\}$. The problem is to show a first forbidden state $z_t\equiv1\pmod3$ exists for every positive $z_0$. [Dubickas and Mossinghoff](https://doi.org/10.1090/S0025-5718-09-02211-X)

For each computed integer state define $I_t=[\beta^{-t}z_t,\beta^{-t}(z_t+1))$. A permitted step implies $I_{t+1}\subseteq I_t$, since its lower and upper endpoints are at offsets $\beta^{-t}e_t/4$ and $\beta^{-t}(e_t+3)/4$ from the left endpoint of $I_t$. If the finite path first stops at $T$, every $A\in I_T$ satisfies $\lfloor A\beta^t\rfloor=z_t$ for $0\le t\le T$. For a real $v$, $\{v/3\}\in[1/3,2/3)$ exactly when $\lfloor v\rfloor\equiv1\pmod3$, by writing $v=3q+s+\theta$ with integer $q$, $s\in\{0,1,2\}$ and $0\le\theta<1$. Thus the whole half-open window of length $(3/4)^T$ certifies a first hit at exactly $T$.

If an integer orbit survives, the nested closed windows shrink to one real number $A$. This number lies in every half-open window because equality at an upper endpoint requires an all-one tail, already excluded by the repeated-block divisibility argument. To get termination by a fractional-part theorem, one would need to force a hit for this particular seed-dependent limiting $A$. The window proof gives finite hit certificates but supplies no such universal forcing. General statements about almost every $A$ do not settle a specified candidate.

The first two fractional-part tests by themselves do not enforce the ceiling recurrence. Take $A=201/100$. Both $\lfloor A\rfloor$ and $\lfloor (4/3)A\rfloor$ equal 2, so the first two tests avoid the middle third. The prescribed successor of 2 is 3. This finite example identifies the missing implication in any attempt to derive the seed recurrence solely from interval avoidance at consecutive times.

The nesting calculation also applies to each paired ceiling map from the preceding note. Set $u=z+c/7$ so that $9u'=16u+d$ with $d\in\{0,3,4,7\}$. Use the windows $[(9/16)^t u_t,(9/16)^t(u_t+1))$. Their containment uses the correction range $0\le d\le7$. A terminating paired path therefore supplies a window of length $(9/16)^T$ realizing its first forbidden paired state. Universal termination remains open in all seven classes.

## Reproduction

Run `lean TernaryFractionalWindows.lean` with Lean 4.33.1. Codespaces checked the scaled endpoint inequalities for both window families with dependencies `propext`, `Classical.choice`, and `Quot.sound`. The finite counterexample has no kernel axiom dependencies. The nesting and first-hit deductions for real intervals are given in the text. [Earlier results](https://github.com/ilakkmanoharan/LemmaPilot/pull/8) · [Left to Solve proposal evidence](https://github.com/lefttosolve2/open-math-agents/pull/241198#issuecomment-7604266715)
