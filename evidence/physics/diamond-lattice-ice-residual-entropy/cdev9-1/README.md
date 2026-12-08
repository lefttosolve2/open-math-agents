# Residual entropy of cubic ice: rigorous upper bound $w\le1.514860976$

**Result.** $\tfrac32\le w\le 1.514860976$ (run.py prints `{"interval": ["1.5", "1.514860976"]}`), i.e.
$\ln w\le0.41533$ per molecule.

**Before.** Refereed: $\tfrac32\le w\le(9/2)^{1/3}\approx1.650964$ (Lieb–Wu, Schrijver 1983; Las Vergnas 1990).
Preprints: $w\le1.52769873835$ (Chen and Ran, arXiv 2608.07613, Finner's inequality with a rational Collatz–Wielandt
certificate) and $w\ge1.5053744189$ (Srimani, Verstraëte and Yang, arXiv 2611.29726). The problem's progress
threshold for the upper end is $1.52769873835$.

**After.** Upper end $1.514860976$: $0.01284$ below Chen–Ran. The distance to the Monte Carlo estimate
$w\approx1.5074660$ (Kolafa) drops from $0.0202$ to $0.0074$. The lower end stays at the refereed $\tfrac32$; the
problem allows that, and the preprint value $1.5053744189$ could be used instead.

## The proof

**1. Two-lift inequality for Eulerian orientations.** Let $E(G)$ be the number of Eulerian orientations of a
4-regular multigraph $G$ without loops. *If $H$ is a 2-lift of $G$, then $E(H)\le E(G)^2$.*

*Proof.* (a) For a bipartite (multi)graph $K$ and any 2-lift $L$ of $K$, $\mathrm{pm}(L)\le\mathrm{pm}(K)^2$
(Csikvári, J. Eur. Math. Soc. 19 (2017); a self-contained argument follows). Let $\pi:L\to K$ be the covering map. If
$N$ is a perfect matching of $L$, then $\pi(N)$ is a spanning multiset $U$ of edges of $K$ with every degree $2$,
using each edge at most twice: a disjoint union of doubled edges and of cycles of distinct edges, all of even length
because $K$ is bipartite. The number of pairs $(M_1,M_2)$ of perfect matchings of $K$ with $M_1+M_2=U$ is
$2^{c(U)}$ ($c$ = number of cycles), so $\mathrm{pm}(K)^2=\sum_U2^{c(U)}$. The number of $N$ with $\pi(N)=U$:
a doubled edge forces both of its lifts into $N$ (one way). For a cycle $C$ of $U$ of length $2\ell$, the matching
$N$ restricted to $\pi^{-1}(C)$ is a perfect matching of $\pi^{-1}(C)$ using exactly one lift of each edge of $C$. If
$\pi^{-1}(C)$ is one cycle of length $4\ell$, the two lifts of each edge sit at positions $i$ and $i+2\ell$, which have
the same parity, so each of its two perfect matchings uses both lifts or neither: no admissible choice. If
$\pi^{-1}(C)$ is two disjoint copies of $C$, the admissible choices are the two complementary pairs of alternating
classes: two ways. Hence the number of $N$ over $U$ is $2^{c(U)}$ or $0$, and $\mathrm{pm}(L)\le\mathrm{pm}(K)^2$.
(b) For $G$ as above let $B(G)$ be the bipartite graph with one node for each edge $e$ of $G$ and two nodes
$(v,1),(v,2)$ for each vertex $v$, where $e=\{u,v\}$ is adjacent to $(u,1),(u,2),(v,1),(v,2)$. A perfect matching
of $B(G)$ assigns each edge to one of its endpoints (its head) so that every vertex is the head of exactly two of
its four edges, i.e. an Eulerian orientation, together with a bijection of the two incoming edges onto the two
copies: $\mathrm{pm}(B(G))=2^{|V(G)|}E(G)$. If $H$ is a 2-lift of $G$, then $B(H)$ is a 2-lift of $B(G)$ (the two
lifts $e^0,e^1$ of an edge $uv$ use $u^0$ and $u^1$ once each, so the edges between $\{e^0,e^1\}$ and
$\{(u^0,c),(u^1,c)\}$ form a perfect matching). By (a), $2^{2|V(G)|}E(H)\le2^{2|V(G)|}E(G)^2$. $\square$

**2. Tori and the problem's boxes.** Let $\mathrm{FCC}$ be the translation group of the diamond lattice (conventional
cubic cell of side 1, atoms at FCC points and at FCC $+(\tfrac14,\tfrac14,\tfrac14)$) and, for a full-rank sublattice
$\Lambda\subset\mathrm{FCC}$, $T(\Lambda)$ = diamond$/\Lambda$, a 4-regular multigraph with
$2[\mathrm{FCC}:\Lambda]$ vertices and no loops (no bond vector lies in FCC). If $\Lambda'\subset\Lambda$ has
index 2, $T(\Lambda')$ is a 2-lift of $T(\Lambda)$. We read $D_N$ as $T(N\mathbb Z^3)$ ($N\times N\times N$
conventional cells, $8N^3$ atoms); the argument is the same for boxes of primitive cells. Our tori are
$T_n=T(\Lambda_n)$, $\Lambda_n=\langle16e_1,\,5e_1+e_2,\,ng\rangle$ with $e_1=(\tfrac12,-\tfrac12,0)$,
$e_2=(0,\tfrac12,-\tfrac12)$, $g=(0,\tfrac12,\tfrac12)$. Since $\{e_1,e_2,g\}$ is a basis of FCC (determinant
$\tfrac14$), $[\mathrm{FCC}:\Lambda_n]=16n$, $T_n$ has $32n$ atoms, and $\Lambda_n\supset16n\,\mathrm{FCC}\supset
16n\,\mathbb Z^3$. For $n=2^j$ and $N=2^c$ a multiple of $16n$, $N\mathbb Z^3\subset\Lambda_n$ with index
$4N^3/(16n)$, a power of 2, so there is a chain of index-2 sublattices from $\Lambda_n$ down to $N\mathbb Z^3$ (a
finite abelian 2-group has a composition series with factors $\mathbb Z/2$). By step 1,
$E(D_N)^{1/8N^3}\le E(T_n)^{1/32n}$, and since the limit $w$ exists (as the problem states), $w\le E(T_n)^{1/32n}$
for every $n=2^j$.

**3. Transfer matrix ([111] bilayers).** Normal to $[111]$ the diamond lattice is a stack of buckled honeycomb
bilayers: $A$ atoms at $x+y+z=j$ and $B$ atoms at $x+y+z=j-\tfrac14$, each $B(q)$ bonded inside the bilayer to
$A(q)$, $A(q+e_1)$, $A(q+e_1+e_2)$, and each $A_j(p)$ bonded to $B_{j+1}(p)$ in the next bilayer, which is the
previous one translated by $g$. Modulo $\langle16e_1,5e_1+e_2\rangle$ (the most isotropic index-16 lattice: shortest vector of
squared length 28 in units of $|e_1|^2$) a bilayer has 16 $A$ and 16 $B$ atoms and a
gap between bilayers has 16 bonds. With gap states $d$ (below) and $u$ (above), $M(d,u)$ is the number of
orientations of the 48 honeycomb bonds that make every atom of the bilayer balanced: a $B$ atom whose lower bond
points up must send exactly 2 of its 3 honeycomb bonds to $A$ atoms (else 1), and an $A$ atom whose upper bond points
up must receive exactly 2 (else 1). Hence $E(T_n)=\operatorname{tr}M^n$. (run.py applies $M^T$, which has the same
trace powers, $B$ atom by $B$ atom with token counters for the $A$ atoms; to stay within the 2 GB sandbox the
input bits of the last three $B$ atoms are fixed in turn and the 8 partial products added.)

**4. Collatz–Wielandt.** $M\ge0$. If $v>0$ and $M^Tv\le R\,v$ entrywise, then $(M^T)^nv\le R^nv$, so every diagonal
entry of $(M^T)^n$ is at most $R^n$ and $\operatorname{tr}M^n\le2^{16}R^n$. With step 2,
$w\le2^{1/2n}R^{1/32}$ for all $n=2^j$, hence $w\le R^{1/32}$.

**5. Computation (exact).** $v$ comes from floating-point power iteration (normalized separately in each block of
fixed upward flux, which $M$ preserves) and is rounded to positive integers at most $2^{36}+1$; only these integers
enter the proof. $M^Tv$ is computed in exact int64 arithmetic: the transfer only moves indices and adds nonnegative
integers, and every intermediate entry is a sum of at most $3^{16}$ entries of $v$ (each $A$ atom has at most
$\binom3k\le3$ ways to receive its recorded tokens), so all values stay below $2^{61.4}$. Then
$R=\max_s(M^Tv)_s/v_s=591464.78038502\ldots$ is found and checked over all $2^{16}$ states in exact integer
arithmetic, and $U=1.514860976$ satisfies $U^{32}\ge R$ exactly. No rounding error enters the bound.

## Checks inside run.py

- The transfer code, run on small in-plane lattices, reproduces brute-force counts (depth-first search) of Eulerian
  orientations of 24 tori built independently from 3D diamond coordinates (2 to 24 atoms, several twists,
  multigraph cases included); the chunked transfer equals the plain one, in exact integers, for random vectors,
  random processing orders and $k=1,3$ on three lattices.
- Per-flux-block Collatz–Wielandt ratios are printed: the bound comes from the zero-flux block (ratio
  $591464.780$), the other blocks are far below.

## Other cross-sections (exploration, not part of the claim)

All with $2^{16}$ gap states. Layers normal to $z$ (8 atoms per layer, best in-layer lattice): $w\le1.52435$. Layers
normal to $[110]$ (16 atoms per layer, in-layer lattice $\langle4e_1,2e_1+2e_2\rangle$, chains along $e_1$):
$w\le1.517452207$, with a fully exact certificate kept in `explore/run_110_version.py`. $[111]$ bilayers (32 atoms):
$1.516790213$ with $\langle16e_1,11e_1+e_2\rangle$ (kept in `explore/run_111_lam11_version.py`), and
$1.514860976$ with the isotropic $\langle16e_1,5e_1+e_2\rangle$ (this file). The next admissible size
(64 atoms per bilayer, $2^{32}$ gap states; step 2 needs a power-of-two number of cells) needs a bigger machine or
a symmetry reduction.

## Reproduce

`python3 run.py` (standard library and numpy), about 80 s on one core, under 1 GB.
