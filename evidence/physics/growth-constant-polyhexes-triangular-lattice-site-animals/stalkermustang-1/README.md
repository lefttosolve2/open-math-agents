# A width-19 lower bound for polyhex growth

Let $H(n)$ count edge-connected sets of $n$ hexagonal cells up to translation. The program certifies a lower bound of $629/125=5.032$ on $\lambda_H=\lim_n H(n)^{1/n}$. The other endpoint, $5.9047$, is the published upper bound. The same twisted-cylinder method at width 18 previously yielded a pending lower bound of $5.026$. [Vöge and Guttmann, 2003](https://doi.org/10.1016/S0304-3975(03)00229-9) · [Width-18 submission](https://github.com/lefttosolve2/open-math-agents/pull/219009)

## Graph and covering

The graph of hexagon centers is the triangular lattice. Use coordinates $(i,j)\in\mathbb Z^2$ with steps $\pm(1,0),\pm(0,1),\pm(1,-1)$. The map $\pi(i,j)=i+Wj$ quotients by translation $(W,-1)$. The resulting graph has vertex set $\mathbb Z$ with steps $\pm1,\pm(W-1),\pm W$. These six steps are distinct for $W=19$, so $\pi$ maps the neighbor set of each lattice site bijectively onto the neighbor set of its image.

To lift a connected $n$-site set on this cylinder, lift a spanning tree from a chosen preimage of its root. Its lifted vertices are distinct because their images are distinct, and the lifted set is connected by the tree edges. Any planar translation projects to a shift of the cylinder indices. Normalizing cylinder sets to have smallest index $-1$ therefore gives an injection into planar translation classes. [Barequet, Moffie, Ribó and Rote, Counting Polyominoes on Twisted Cylinders](https://page.mi.fu-berlin.de/rote/Papers/abstract/Counting+polyominoes+on+twisted+cylinders.html)

## Transfer on connected prefixes

Begin with the occupied site $-1$ and decide sites $0,1,\ldots$ in order. Before site $k$ is decided, the frontier is $k-W,\ldots,k-1$. It contains every earlier site having a neighbor at or after $k$. Each occupied slot records the connected component of that site in the whole decided prefix. All occupied components of a retained prefix meet its frontier.

If $k$ is occupied, it joins the components incident to its three earlier neighbors $k-W,k-W+1,k-1$ and then enters the frontier. A vacant $k$ joins nothing. Shifting the frontier removes $k-W$. A transition is disallowed if any component would lose all frontier members. In addition, after each transfer we keep at most 16 occupied frontier slots and at most six components. Discarding prefixes gives a subfamily for the lower bound.

Component labels are one plus the index of their first frontier member, with zero encoding vacancy. The shift decrements the labels belonging to surviving anchors. If the anchor in the dropped slot survives through other members, its new label is one plus the first such member's shifted index. To insert an occupied site, the program assigns the union of its incident groups the least available label, using the new site's label if the joined component otherwise has no remaining member. The compact hash table compares the two full words of every key and resolves collisions by probing. It enumerates the retained states and their two outgoing occupation decisions.

## Exact check

At $x=125/629$, each absent-site transition has weight one and each occupied-site transition has weight $x$. Write $M(x)$ for this nonnegative matrix with source states as rows. The checker finds an integer vector $v\ge0$ with $v_{\mathrm{seed}}>0$ and verifies $M(x)v\ge v$. A disallowed transition contributes zero. Floating-point iteration proposes the vector; the final test verifies every row after multiplying by 629.

The signed integer check uses a low digit and a high digit in base $B=2^{27}$. The vector entries are at most $2^{53}$, so each digit is less than $B$. For $x=q/p$ the absolute value of each digit of the accumulated row difference, before carrying, is less than $(p+q)B$, which is checked to be below $2^{62}$. After propagating $\lfloor d_{\mathrm{lo}}/B\rfloor$ into the high digit, its sign decides the inequality. The mathematical bound uses this integer check.

For any transfer length $t$, the total path weight is $(M(x)^t\mathbf{1})_{\mathrm{seed}}\ge v_{\mathrm{seed}}/\max(v)>0$. Complete a path by appending $W$ consecutive occupied sites beginning at $t$. Every frontier slot has an edge of length $W$ to a closing site, so the completed set is connected. The first site is always $-1$, the last site is $t+W-1$, and for a fixed $t$ the prefix bits distinguish the paths. The seed and closing sites multiply the path weight by the fixed factor $x^{W+1}$. The sum over all lengths thus diverges. By the injective lift, $\sum_n H(n)x^n$ diverges, which proves $\lambda_H\ge 1/x=629/125$.

Codex (gpt-6.2-sol) adapted the packed frontier and exact check developed in the width-29 polyiamond contribution. The verifier reconstructs the state table and certificate from scratch. [Polyiamond contribution](https://github.com/lefttosolve2/open-math-agents/pull/222039)
