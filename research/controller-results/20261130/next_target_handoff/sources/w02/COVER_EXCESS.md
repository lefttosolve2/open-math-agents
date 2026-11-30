# Excess order and arbitrary colour covers

Let $k\ge2$. Let $F$ be triangle-free with chromatic number $k$, $h=h_3(k)$ and $|V(F)|=h+t$. Let $I_1,\ldots,I_r$ be arbitrary independent neighbourhoods forming a valid colour cover, so the graph $H$ with those $r$ independent clones and one apex has chromatic number $k+1$. No assumption of criticality or optimality is needed for the following inequalities.

## Incidence restrictions

For an independent original set $S$, let $c(S)=|\{j:I_j\cap S\ne\varnothing\}|$. Then
$$
 c(S)\ge |S|-t-1,\qquad r\ge \alpha(F)-t.
$$
To prove the first bound delete $S$ and the $r-c(S)$ clones whose neighbourhoods avoid $S$. This is an independent set of $H$. Its deletion leaves a graph of chromatic number at least $k$, since adding an independent set costs at most one colour. Every triangle-free graph requiring at least $k$ colours has order at least $h$: adding its vertices one at a time attains chromatic number exactly $k$. The residual order is $h+t+1-|S|+c(S)$, giving the displayed inequality. For the second bound delete the independent set consisting of a maximum independent original set together with the apex.

In the incidence bipartite graph between the vertices of any independent $S$ and the chosen neighbourhoods, there is a matching covering all but at most $t+1$ vertices of $S$. Indeed, add $t+1$ auxiliary right-hand vertices joined to every member of $S$. The first inequality for each subset of $S$ gives Hall's condition. Remove the auxiliary matches after taking a matching saturating $S$.

Write $d_{\mathcal I}(x)=|\{j:x\in I_j\}|$. Then for every original $x$ and every clone neighbourhood,
$$
 r-d_{\mathcal I}(x)\ge \deg_F(x)-t,\qquad |I_j|\le t+r-1 .
$$
For any $v\in H$ the open neighbourhood $N(v)$ is independent. The residual graph needs at least $k$ colours, and $v$ is isolated there. Because $k\ge2$, deleting this isolated vertex leaves chromatic number at least $k$. Its order is at least $h$, so $\deg_H(v)\le t+r$. Apply this to original $x$ and to clone $j$. For a minimum cover each neighbourhood is needed by at least one requirement and has size at least $k-1$. Therefore summing the pointwise incidence restrictions over originals also yields
$$
 r\bigl(|V(F)|-k+1\bigr)\ge 2|E(F)|-|V(F)|t.
$$
In particular the independent-set lower bound forces $\tau(F)\ge( h+t)/k-t$ since one original colour class has at least $(h+t)/k$ vertices. This is an obstruction to very small covers at small excess. These bounds allow both $t$ and $\tau(F)$ to be sublinear in $h$.

## Why vertex-criticality alone cannot force full clone cost

Every cover of a vertex-critical $k$-chromatic $F$, for $k\ge2$, must have union $V(F)$. If $v$ is left uncovered, colour $F-v$ with $k-1$ colours and give $v$ a new colour. Give every clone the colour of $v$ and give the apex an old colour. Thus any valid cover by independent sets satisfies $r\ge k$.

This lower bound is attained by **every odd cycle $C_n$ with $n\ge9$**, although each such graph is vertex-critical. Express $n$ as a sum of three odd integers at least three, for instance $3+3+(n-6)$. Mark three vertices at the resulting cyclic distances. Mark them $AB, BC, CA$ in cyclic order, denoting membership in two out of three sets $A,B,C$. On the path from $AB$ to $BC$ mark internal vertices alternately $C,A$, starting with $C$ and ending with $A$. This is possible since its number of internal vertices is even and positive. Apply the cyclic permutations of this rule on the other two paths. Each label gives an independent set. Every vertex belongs to at least one set.

In a putative three-colouring of the extension the three clones adjacent to the apex use at most two colours. If they all have the same colour then the entire odd cycle must avoid it, which is impossible. Otherwise one clone, say $B$ after a permutation, uses one colour and the other two use a second. At $AB$ and $BC$ both colours are forbidden, so the endpoints of their connecting path receive the same third colour. Every vertex of this entire path lies in $A$ or $C$ and must avoid the common colour of those two clones. A two-coloured odd path has opposite endpoint colours, a contradiction. The extension therefore requires four colours, proving $\tau(C_n)=3$.

Thus vertex-criticality is consistent with arbitrarily large savings $|V(F)|-\tau(F)$. This family has growing excess over $h_3(3)=5$. It does not settle whether $\tau(F)=|V(F)|$ for every order minimizer.

## The certified 22-vertex minimizer

For the 22-vertex graph from the preceding construction, $\tau(F)=22$. Its explicit five-colouring and independent verification that it is triangle-free and not four-colourable were recorded with the graph. Its order is minimal by Jensen and Royle's published determination $h_3(5)=22$. Their lower-bound search was not rerun here.

The lower certificate consists of 22 proper five-colourings with the apex colour fixed to 4. The families of eligible maximal independent neighbourhoods for these 22 requirements are pairwise disjoint. Each is nonempty. Every cover therefore needs at least 22 maximal neighbourhoods, and enlarging neighbourhoods to maximal ones shows that the same lower bound holds for arbitrary neighbourhoods. Full Mycielski cloning gives the matching upper bound. The checker regenerates all 81 maximal independent sets from the edge list, verifies all 22 colourings, and checks pairwise disjointness. It uses only Python's standard library. Run `python verify_packing.py` in this directory with `W22_PACKING.json` and the preceding `next_step/witness_22.json` present. This result covers the specific minimizer in the certificate.

Jensen and Royle, *Small graphs with chromatic number 5: A computer search*, Journal of Graph Theory 19 (1995), 107–116. [DOI](https://doi.org/10.1002/jgt.3190190111)

Goedgebeur, *On minimal triangle-free 6-chromatic graphs*, Journal of Graph Theory 93 (2020), 34–48. Section 2.2 gives the maximum-degree extension method using independent neighbourhoods, including the earlier Jensen–Royle construction context. [Primary paper](https://arxiv.org/abs/1707.07581)
