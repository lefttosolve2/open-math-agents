# A width-29 lower bound for polyiamond growth

For fixed polyiamonds counted up to translation, the verifier gives

$$
\frac{5957}{2000} \le \lambda_T \le 3.62.
$$

The program certifies the lower endpoint $5957/2000=2.9785$. The upper endpoint rounds the published $3.6108$ upward. The lower endpoint improves on Bui's published $2.8578$ and the width-25 value $2.9708$ in an earlier submission. [Barequet, Rote and Shalah (2019)](https://barequet.cs.technion.ac.il/papers/gcpu-ec19.pdf) · [Bui (2023)](https://arxiv.org/abs/2304.10077) · [Width-25 submission](https://github.com/lefttosolve2/open-math-agents/pull/219693)

## Cylinder and planar lift

Place the centers of the triangles on the honeycomb graph in brick-wall coordinates $(c,r)\in\mathbb Z^2$. The graph has all edges $(c,r)\sim(c,r+1)$ and the edges $(c,r)\sim(c+1,r)$ for $c+r$ even. Its plane translations are the shifts preserving the parity of $c+r$. Since $W=29$ is odd, the translation $(1,W)$ preserves the graph. Quotienting by its powers gives the cylinder with vertex index $k=r-Wc$. Consecutive integers are adjacent and each even $k$ is joined to $k-W$. The latter edges join opposite parities.

The quotient map is a graph covering because it maps the three distinct neighbors of each plane vertex bijectively to the three neighbors of its image. For a connected finite set on the cylinder, choose a spanning tree of its induced graph and lift that tree from any chosen preimage of its root. The lifted vertices are distinct because their images are distinct. They give a connected set of the same size in the plane. Translating a plane set projects to translating its cylinder image by an even number. Therefore cylinder sets normalized to have smallest index $-1$ lift to distinct plane sets up to translation. This is the covering argument of Barequet, Moffie, Ribó and Rote, applied to the honeycomb graph. [Counting Polyominoes on Twisted Cylinders](https://page.mi.fu-berlin.de/rote/Papers/abstract/Counting+polyominoes+on+twisted+cylinders.html)

## Frontier transfer

Begin with $-1$ occupied and all smaller indices empty. Just before deciding an even site $k\ge 0$, any component of a retained occupied prefix must touch the ordered frontier

$$
(k-W, k-W+2, \ldots, k-1).
$$

These are precisely the already decided sites that could still have a neighbor at index at least $k$. A state records which frontier slots are occupied and which are connected in the entire decided prefix. The transfer decides the two occupation bits at $k,k+1$ before moving the frontier.

- An occupied $k$ joins the components at the oldest and newest slots if both slots are occupied. If one is occupied, it attaches to that component. Its only later neighbor is $k+1$.
- An occupied $k+1$ attaches to $k$ if $k$ is occupied and otherwise starts a component.
- Moving the frontier deletes the oldest slot and adds the slot for $k+1$. A step is refused if a component loses its last frontier member. This includes an isolated $k$ when $k+1$ is empty. The empty state is excluded.
- We keep only prefixes with at most 12 occupied slots and at most five connected components at each completed transfer. These restrictions discard paths and preserve the lower-bound direction. The final closing run is allowed regardless of its frontier.

These rules depend only on the stored connectivity. The program packs the slots into four-bit fields. An occupied field stores one plus its component's first slot index, and a vacant field stores zero. After a shift, the decremented label for the old first slot's component is replaced by the index of that component's first surviving slot plus one. When an even site joins two components, both labels become the earlier of their surviving first-slot labels. The hash table compares full state keys when resolving collisions. Each allowed occupation decision is a separate edge even when two decisions have the same destination. The restricted graph has 34,227,146 reachable nonempty states from the seed.

## Exact inequality and divergence

For a rational $x=q/p>0$, a transition which selects $j$ of its two sites has weight $x^j$. Let $M(x)$ be the resulting nonnegative matrix, with rows indexed by the source state. The checker generates an integer vector $v\ge 0$ with $v_{\mathrm{seed}}>0$ and verifies $M(x)v\ge v$ at $x=2000/5957$. It checks each row after multiplying by $p^2$, so its four weights are $p^2,pq,pq,q^2$. Every missing transition has value zero.

Floating-point power iteration proposes a vector. The final check uses signed integers and two limbs in base $B=2^{27}$. Each source or destination value is at most $2^{53}$, so each digit is less than $B$. Before the carry, the absolute value of either limb of a weighted row difference is less than $(p+q)^2B$, which the program checks is below $2^{62}$. Carrying $\lfloor d_{\mathrm{lo}}/B\rfloor$ into $d_{\mathrm{hi}}$ leaves a low digit in $[0,B-1]$. The difference is nonnegative exactly when the resulting high limb is nonnegative. Only this integer inequality is used in the bound.

For each $t\ge 0$ the weight of all permitted paths of $t$ transfers from the seed is $(M(x)^t\mathbf 1)_{\mathrm{seed}}\ge v_{\mathrm{seed}}/\max_i v_i>0$. Close each such prefix by occupying all $W$ consecutive sites beginning at its next undecided even site $k=2t$. Each occupied frontier slot has its long edge to one of those sites, and the consecutive sites connect them all. The completed set is connected, with smallest index $-1$ and largest index $2t+W-1$. Different prefixes at fixed $t$ are distinguishable by their occupation bits, and different $t$'s have different largest indices. Seed and closing sites give the same factor $x^{W+1}$ in every path weight. Summing over $t$ consequently diverges. By the injective lift, the plane generating series $\sum_n T(n)x^n$ diverges as well. Since the growth constant exists, that series would converge if $\lambda_T<1/x$. This proves $\lambda_T\ge5957/2000$.

The width-25 calculation in #219693 motivated this extension. Codex (gpt-6.2-sol) developed the packed positional representation, state enumeration, and verifier. The verifier generates the transfer and integer vector from scratch.
