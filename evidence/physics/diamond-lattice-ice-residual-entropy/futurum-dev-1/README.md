# An upper bound for the ice constant of the diamond lattice (cubic ice)

Problem: https://lefttosolve.com/physics/p/diamond-lattice-ice-residual-entropy

**Theorem.** Let $E(G)$ be the number of Eulerian orientations (two arrows in, two out at every vertex) of a finite 4-regular multigraph $G$, and let $w=\lim E(D_n)^{1/N_n}$ over periodic boxes $D_n$ of the diamond lattice with $N_n$ vertices. Then
$$
\frac32\ \le\ w\ \le\ 1.5140356 .
$$
The upper end is new and is what **run.py** certifies. The lower end $3/2$ is the Lieb–Wu/Schrijver bound for 4-regular graphs, which the problem statement allows by citation (A. Schrijver, *Bounds on the number of Eulerian orientations*, Combinatorica 3 (1983) 375–380); it is not recomputed or improved here. The exact value of $w$ stays open.

For comparison (bounds named in the problem statement): the best published upper bound is $1.52769873835$ (Chen–Ran, preprint) and the refereed one is $(9/2)^{1/3}\approx1.650964$ (Las Vergnas 1990). Numerical estimates put $w\approx1.50747$.

Precisely, the program proves, for $L_1=2$, $L_2=3$ and the integer $\mu$ it prints:

* for every primitive-cell periodic box $P(n_1,n_2,n_3)$ (defined below) with $4\mid n_1$ and $6\mid n_2$: $E(P)^{1/|P|}\le(2^{24/n_3}\mu)^{1/48}$;
* for every conventional cubic periodic box $C_n$ ($n\times n\times n$ cubic unit cells, $8n^3$ vertices) with $12\mid n$: $E(C_n)^{1/|C_n|}\le(2^{12/n}\mu)^{1/48}$;
* $\mu\le U^{48}$ with $U=1.5140356$ (exact integer comparison).

So $\limsup E^{1/N}\le\mu^{1/48}\le U$ along both families, and $w\le U$ for the limit of the problem statement taken along any sequence of boxes that contains infinitely many of these (see Caveats).

## Reproduction

~~~sh
python3.12 -B run.py
~~~

Python 3.12 with NumPy, one thread, no network, no files. Last line of output, identical to **claim.json**:

~~~json
{"interval": ["3/2", "1.5140356"]}
~~~

Measured on an arm64 Mac, CPython 3.12, one thread: **74 s user CPU, 77 s wall, 0.96 GB peak RSS** natively; **71 s and 92 s** in two runs of the project's Docker sandbox (`tools/oma.sh check`, 1 CPU, 2 GB; the slower one with other jobs on the host), both reported as certified. The certified integer is $\mu=443129880$.

## The lattice and the boxes

Diamond lattice in primitive coordinates: vertices $A(n)$, $B(n)$, $n\in\mathbb Z^3$; edges $A(n)B(n)$ and $A(n)B(n-e_i)$, $i=1,2,3$. (With fcc primitive vectors $a_1=(0,1,1)/2$, $a_2=(1,0,1)/2$, $a_3=(1,1,0)/2$, $A(n)$ at $\sum n_ia_i$ and $B(n)$ at $A(n)+(1,1,1)/4$, these are the four nearest-neighbour bonds.) A periodic box is the quotient by a finite-index lattice $\Lambda\subset\mathbb Z^3$ of translations. $P(n_1,n_2,n_3)$ is $\Lambda=n_1\mathbb Z\times n_2\mathbb Z\times n_3\mathbb Z$ ($2n_1n_2n_3$ vertices). $C_n$ is $\Lambda_c=n\cdot\langle(-1,1,1),(1,-1,1),(1,1,-1)\rangle$, the box of $n^3$ conventional cubic cells, since $(1,0,0)_{\rm cubic}=-a_1+a_2+a_3$ etc.

## Proof

**Lemma 1 (trace inequality).** For a real square matrix $M$, a permutation matrix $P$ of the same size and $m\ge1$: $\operatorname{tr}(M^{2m}P)\le\|M\|_F^{2m}=\big(\sum_{a,b}M_{ab}^2\big)^m$.

*Proof.* $\operatorname{tr}(M^m\cdot M^mP)=\sum_{a,b}(M^m)_{ab}(M^mP)_{ba}\le\|M^m\|_F\,\|M^mP\|_F$ by Cauchy–Schwarz. $P$ only permutes columns, so $\|M^mP\|_F=\|M^m\|_F$, and the Frobenius norm is submultiplicative, $\|M^m\|_F\le\|M\|_F^m$. ∎

**Slab structure.** Let $H$ be a finite 4-regular multigraph without loops, $g$ an automorphism of $H$ and $K\ge2$ even. Suppose $V(H)=S_0\sqcup\dots\sqcup S_{K-1}$ with $g(S_j)=S_{j+1}$ (indices mod $K$), and the edge set is partitioned into sets $E_j$ (both ends in $S_j$) and $C_j$ (one end in $S_j$, the other in $S_{j+1}$), with $g(E_j)=E_{j+1}$, $g(C_j)=C_{j+1}$. It is *not* assumed that $g^K$ is the identity.

**The double $D(S_0)$.** Vertex set $S_0\times\{0,1\}$. For each edge $uv\in E_0$: the two edges $(u,0)(v,0)$ and $(u,1)(v,1)$. For each edge of $C_{K-1}\cup C_0$, with $u$ its end in $S_0$: one edge $(u,0)(u,1)$. $D(S_0)$ is 4-regular (every vertex keeps its degree) and has no loops.

**Lemma 2 (doubling).** $E(H)\le E(D(S_0))^{K/2}$.

*Proof.* Give an edge of $C_j$ the bit 1 if it points from $S_j$ to $S_{j+1}$. For $a\in\{0,1\}^{C_{j-1}}$, $b\in\{0,1\}^{C_j}$ let $M_j[a,b]$ be the number of orientations of $E_j$ which, together with $a$ and $b$, make every vertex of $S_j$ balanced. Then $E(H)=\sum_{c_0,\dots,c_{K-1}}\prod_jM_j[c_{j-1},c_j]$, $c_j\in\{0,1\}^{C_j}$. Since $g$ is an automorphism, $M_{j+1}[a\circ g^{-1},b\circ g^{-1}]=M_j[a,b]$. Put $\Omega=\{0,1\}^{C_0}$, $M[a,b]=M_1[a,b\circ g^{-1}]$ for $a,b\in\Omega$, and $a_j=c_j\circ g^j\in\Omega$. Then $M_j[c_{j-1},c_j]=M[a_{j-1},a_j]$ for $1\le j\le K-1$, and $M_0[c_{K-1},c_0]=M[c_{K-1}\circ g^{-1},a_0]=M[\pi a_{K-1},a_0]$, where $\pi a=a\circ g^{-K}$ and $g^K$ permutes $C_0$. Hence $E(H)=\operatorname{tr}(M^KP)$ with $P$ the permutation matrix of $\pi$, and by Lemma 1, $E(H)\le(\sum_{a,b}M[a,b]^2)^{K/2}=(\sum_{a,b}M_0[a,b]^2)^{K/2}$ (the last step re-indexes rows and columns bijectively).

It remains to see $\sum_{a,b}M_0[a,b]^2=E(D(S_0))$. Take an Eulerian orientation of $D(S_0)$. On copy 0 read off the orientation of $E_0$ and, for the connecting edge $(u,0)(u,1)$ coming from a cut edge $e$, the bit $c(e)$ for which $e$ leaves $u$ exactly when the arrow leaves $(u,0)$. Copy 0 is balanced, so this is one of the $M_0[c]$ configurations. On copy 1 reverse all arrows (this keeps every vertex balanced). The reversed arrow of a connecting edge leaves $(u,1)$ exactly when the original leaves $(u,0)$, so the reversed copy 1 is again one of the $M_0[c]$ configurations with the *same* $c$. This is a bijection between Eulerian orientations of $D(S_0)$ and triples ($c$, configuration, configuration). ∎

**The graphs $H_1$ and $H_2$.** Fix $L_1,L_2\ge2$ and $n_2,n_3$.

* $H_1(n_2,n_3)$: vertices $X(\varepsilon_1,n)$, $X\in\{A,B\}$, $\varepsilon_1\in\{0,1\}$, $0\le n_1<L_1$, $n_2\in\mathbb Z_{n_2}$, $n_3\in\mathbb Z_{n_3}$. Edges: $A(\varepsilon_1,n)B(\varepsilon_1,n)$; $A(\varepsilon_1,n)B(\varepsilon_1,n-e_i)$ for $i=2,3$, and for $i=1$ if $n_1\ge1$; $A(0,n)A(1,n)$ if $n_1=0$; $B(0,n)B(1,n)$ if $n_1=L_1-1$.
* $H_2(k)$: vertices $X(\varepsilon,n)$, $\varepsilon\in\{0,1\}^2$, $0\le n_1<L_1$, $0\le n_2<L_2$, $n_3\in\mathbb Z_k$. Edges: (a) $A(\varepsilon,n)B(\varepsilon,n)$; (b) $A(\varepsilon,n)B(\varepsilon,n-e_i)$ for $i\in\{1,2\}$ with $n_i\ge1$; (c) for $i\in\{1,2\}$: $A(\varepsilon,n)A(\varepsilon\oplus e_i,n)$ if $n_i=0$ and $B(\varepsilon,n)B(\varepsilon\oplus e_i,n)$ if $n_i=L_i-1$ (one edge per unordered pair); (d) $A(\varepsilon,n)B(\varepsilon,n-e_3)$.

$H_2(k)$ has $8L_1L_2k$ vertices. Geometrically the block of $L_1\times L_2$ primitive cells is reflected in its faces; the faces are $\{111\}$ planes and each cuts only bonds perpendicular to it, so every seam looks locally like the eclipsed bond of hexagonal ice. This is why the bound is tight (Remark at the end); the proof does not use this picture.

**Lemma 3.** (i) If $2L_1\mid n_1$ and $2L_2\mid n_2$ then $E(P(n_1,n_2,n_3))\le E(H_2(n_3))^{\,n_1n_2/(4L_1L_2)}$. (ii) If $2L_1\mid n$ and $L_2\mid n$ then $E(C_n)\le E(H_2(2n))^{\,n^2/(2L_1L_2)}$.

*Proof.* (i) Apply Lemma 2 to $H=P(n_1,n_2,n_3)$ with $g$ = translation by $L_1e_1$, $S_j=\{jL_1\le n_1<(j+1)L_1\}$, $K=n_1/L_1$, $C_j$ = the edges $A(n)B(n-e_1)$ with $n_1=(j+1)L_1$. An edge changes $n_1$ by $0$ or $1$, so this is a slab structure, and by the definitions $D(S_0)=H_1(n_2,n_3)$ (copy index $\varepsilon_1$; the cut edge at $A(n)$, $n_1=0$, becomes $A(0,n)A(1,n)$, the cut edge at $B(n)$, $n_1=L_1-1$, becomes $B(0,n)B(1,n)$). So $E(P)\le E(H_1(n_2,n_3))^{n_1/(2L_1)}$. Apply Lemma 2 again to $H=H_1(n_2,n_3)$ with $g$ = translation by $L_2e_2$ (acting on both copies), $S_j=\{jL_2\le n_2<(j+1)L_2\}$, $K=n_2/L_2$, $C_j$ = the edges $A(\varepsilon_1,n)B(\varepsilon_1,n-e_2)$ with $n_2=(j+1)L_2$. The seam edges $AA$, $BB$ of $H_1$ join vertices with the same $n_2$, so they lie in the $E_j$ and are copied; $D(S_0)=H_2(n_3)$. So $E(H_1(n_2,n_3))\le E(H_2(n_3))^{n_2/(2L_2)}$.

(ii) All vectors of $\Lambda_c$ have first coordinate in $n\mathbb Z$, so $n_1\bmod n$ is well defined on $C_n$; take $g$ = translation by $L_1e_1$, $S_j=\{n_1\bmod n\in[jL_1,(j+1)L_1)\}$, $K=n/L_1$ (even). Here $g^K$ is the translation by $ne_1\notin\Lambda_c$, which is why Lemma 2 allows $g^K\ne1$. Every vertex of $S_0$ has a representative with $0\le n_1<L_1$ (shift by multiples of $n(1,-1,1)\in\Lambda_c$), unique up to $\{\lambda\in\Lambda_c:\lambda_1=0\}=\{n(0,2c,2b)\}=\{0\}\times2n\mathbb Z\times2n\mathbb Z$. Hence $S_0$ with its internal and cut edges is the same as the slab of $P(\cdot,2n,2n)$, $D(S_0)=H_1(2n,2n)$ and $E(C_n)\le E(H_1(2n,2n))^{n/(2L_1)}$. The second step of (i) with $n_2=2n$ ($K=2n/L_2$, even) gives $E(H_1(2n,2n))\le E(H_2(2n))^{n/L_2}$. ∎

**Layer transfer matrix.** A *layer* of $H_2$ is the set of its $8L_1L_2$ vertices with a fixed $n_3=z$. The only edges between layers are (d), from $A(\varepsilon,n_1,n_2,z)$ to $B(\varepsilon,n_1,n_2,z-1)$; there are $q=4L_1L_2$ of them between consecutive layers. For $a,b\in\{0,1\}^q$ (bit 1 = arrow points from layer $z-1$ to layer $z$) let $T[a,b]$ be the number of orientations of the edges (a),(b),(c) of one layer such that, with the edges (d) below oriented by $a$ and above by $b$, every vertex of the layer is balanced. All layers are identical, so $E(H_2(k))=\operatorname{tr}(T^k)$.

**Lemma 4.** Let $T\ge0$ be an $N\times N$ matrix, $v>0$ a vector and $\mu$ a number with $\sum_av_aT[a,b]\le\mu v_b$ for all $b$. Then $\operatorname{tr}(T^k)\le N\mu^k$.

*Proof.* By induction $\sum_av_a(T^k)[a,b]\le\mu^kv_b$. All terms are nonnegative, so $v_b(T^k)[b,b]\le\mu^kv_b$, i.e. $(T^k)[b,b]\le\mu^k$. ∎

**Proof of the theorem.** With $N=2^q$, $q=4L_1L_2$, and $|P|=2n_1n_2n_3$: by Lemmas 3(i) and 4,
$E(P)^{1/|P|}\le(2^q\mu^{n_3})^{1/(8L_1L_2n_3)}=(2^{q/n_3}\mu)^{1/(8L_1L_2)}$. By Lemmas 3(ii) and 4, with $|C_n|=8n^3$: $E(C_n)^{1/|C_n|}\le(2^q\mu^{2n})^{1/(16L_1L_2n)}=(2^{q/(2n)}\mu)^{1/(8L_1L_2)}$. With $L_1=2$, $L_2=3$: $q=24$, $8L_1L_2=48$, and the divisibility conditions are $4\mid n_1$, $6\mid n_2$, resp. $12\mid n$. ∎

## What run.py verifies

1. **Graph.** `build_layer` constructs one layer of $H_2$ literally from rules (a)–(d) and checks that every vertex has degree 4, that each in-layer edge has two ends and that there are $12L_1L_2$ of them.
2. **Transfer matrix action.** `apply_T(psi, …)` returns the vector $b\mapsto\sum_a\psi_aT[a,b]$ by summing over the vertices of the layer one at a time (state array with one binary axis per edge that has exactly one processed end; at a vertex the six ice-rule patterns are added). It checks that every vertex is used exactly once, no edge is used after both ends are processed, and that the final axes are exactly the upper inter-layer edges. The vertex order and the choice of four "sliced" edges (summed by an explicit outer loop to save memory) do not affect the result.
3. **Proposal (not trusted).** Five floating-point power iterations from the all-ones vector, normalised separately in each sector of fixed number of upward arrows ($T$ conserves this number).
4. **Certificate (exact).** $v=\lfloor2^{28}x\rfloor+1$ is an int64 vector with $1\le v\le2^{28}+1$. $v^tT$ is computed by the same routine in int64; $\mu$ is the integer $\max_b\lceil(v^tT)_b/v_b\rceil$; then $(v^tT)_b\le\mu v_b$ is checked for all $2^{24}$ states twice, vectorised in int64 and one by one with Python integers.
5. **Root.** $p^{48}\ge\mu\cdot10^{7\cdot48}$ is checked with Python integers for $U=p/10^7$; also $3/2<U$.

Any positive $v$ gives a valid bound, so the floating-point part can only make the result weaker, never wrong. Every failed check raises (no `assert`), before the interval line is printed.

## Exactness

The certificate uses only integer additions and comparisons. In `apply_T` with `exact=True` each new entry is a sum of at most 6 old entries (the six ice patterns, each contributing one array slice), and the guard `6*max(entry) < 2**62` is evaluated before every vertex step, so no int64 addition can wrap; the accumulation over slices is guarded by `max+max < 2**62`. `mu*(SCALE+1) < 2**62` guards the products $\mu v_b$. The observed magnitudes are far below the limit ($\mu\approx4.4\times10^8$, $v\le2^{28}+1$, so $v^tT<1.2\times10^{17}$). The root step is pure Python integer arithmetic. No floating-point number enters any verified inequality.

## Tests (not part of the folder; run separately)

* **Independent counter.** A separate backtracking program counts Eulerian orientations of explicitly listed multigraphs (written from the definitions above, sharing no code with `build_layer`/`apply_T`). For the blocks $1\times1$ ($k=1,2,3$), $1\times2$ and $2\times1$ ($k=1,2$) its counts of $E(H_2(k))$ equal $\operatorname{tr}(T^k)$ with $T$ built row by row from `apply_T` (114, 2970, 98466; 7074, 3034674; 7074, 3034674). It also confirms the chain of Lemma 3 on explicit graphs, e.g. $E(P(2,2,3))=87546\le E(H_1)=91710\le E(H_2(3))=98466$, $E(P(2,4,2))=2756394\le3034674$, $E(P(4,2,2))=2756394\le E(H_2^{1\times1}(2))^2=2970^2$.
* **Order and slicing independence.** For the $2\times2$ and $2\times3$ blocks, $v^tT$ for a random integer vector is identical for a different vertex order and a different set of sliced edges; rows of $T$ for random basis states conserve the number of upward arrows.
* **Falsification against a true torus.** By Lemma 3 with a $2\times2$ block, the growth rate in $k$ of $E(P(4,4,k))$ must not exceed the $2\times2$ bound $1.5183275$ of the Remark below. Power iteration on the transfer matrix of the true periodic $4\times4$ cross-section (a different layer graph, built separately) gives $1.5145209$ per site, below it. (The analogous run for the periodic $4\times6$ cross-section was too slow in the test harness and was not completed; note that the $4\times4$ torus rate is not constrained by the $2\times3$ bound.)
* **Two implementations.** An earlier version of the transfer step based on `numpy.tensordot` with vertex tensors gave the same integers $\mu$ for the $2\times2$ block (636347, twelve proposal iterations) and for the $2\times3$ block (443165611 with four proposal iterations; the shipped program uses five and gets 443129880).
* **Mutation tests under `python -O`.** Six mutants of run.py each exit with status 1 and print no interval line: upper end lowered by $10^{-7}$ (`root bound`); $\mu$ replaced by $\mu-1$ (`Collatz-Wielandt inequality failed`, so the printed $\mu$ is the least integer that works for this $v$); ice rule changed to "at least two out" (`ice patterns`); the $BB$ seam edges omitted (`does not have degree 4`); `SCALE = 2**44` (`int64 overflow guard`); one entry of $v$ overwritten after the exact pass (`Collatz-Wielandt inequality failed`).

## Caveats

* The upper bound is proved for the two box families stated in the theorem (side conditions $4\mid n_1,6\mid n_2$, or $12\mid n$ for cubic boxes). It bounds $w$ as defined in the problem statement provided the limit there exists along a sequence containing infinitely many such boxes (for instance all cubic boxes); existence of the limit is part of the problem statement and is not proved here.
* The lower end $3/2$ is cited, not computed.
* The proof of Lemmas 1–4 is elementary and self-contained (no preprint is used for the upper bound). I am not aware of this doubling argument in the literature on ice, but did not search exhaustively; Lemma 1 is the standard Cauchy–Schwarz/"chessboard"-type step.
* Timing in the public runner has not been measured; see the measurements above.

**Remark (why it works, and headroom).** The same argument with an $L_1\times L_2=2\times2$ block gives $w\le1.5183275$ (integer $\mu=636347$, exponent $1/32$) in about two seconds. Larger blocks should tighten the bound further but $3\times3$ needs $2^{36}$ states.

Other open pull requests on this problem (claim values only): none were open when this was prepared.

produced with Claude Code (model claude-opus-5-5)
