# Scaled adjacent increments and the cost of near-minimum bases

Write $h(k)=h_3(k)$, $b(k)=h(k)/k$ and $D_k=k(h(k+1)/h(k)-1)$. Normalized monotonicity gives $D_k\ge1$. For $k\ge2$ the colour-cover recurrence supplies an optimal triangle-free $k$-chromatic base $F$ of order $h(k)+t$ with
$$
 t+\tau(F)+1=h(k+1)-h(k)=D_k\,h(k)/k.
$$
Thus $D_k$ controls total extra order, including the apex. Separately the independent-set deletion bound gives $t+\tau(F)\ge\alpha(F)\ge h(k)/k$.

## Positive lower natural density for each constant above two

For every fixed $c>2$, the set $G_c=\{k:D_k<c\}$ has positive lower natural density. At those indices an optimal base has total extra order below $c h(k)/k$. The bases and indices depend on $c$.

Use the ordinary mathematical growth envelope
$$
 (1/2-o(1))k^2\log k\le h(k)\le(2+o(1))k^2\log k .
$$
The two source theorems and their inversions are given below. Fix $L>1$, set $M=\lceil N/L\rceil$ and consider $M\le k<N$. Then $\log(b(N)/b(M))\le\log(4L)+o(1)$. For $D_k\ge c$, the increment of $\log b$ at $k$ is at least $w_k=\log(1+(c-1)/(k+1))$ since $b(k+1)/b(k)=(k+D_k)/(k+1)$. All increments are nonnegative. Using $w_k=(c-1)/k+O_c(k^{-2})$,
$$
 \sum_{\substack{M\le k<N\\k\in G_c}}w_k
 \ge\sum_{k=M}^{N-1}w_k-\log(b(N)/b(M))
 \ge (c-2)\log L-\log4-o(1).
$$
Let $T=|G_c\cap[M,N)|$. The weights decrease, so those $T$ indices contribute at most the sum of the first $T$ weights in the interval. Uniformly for $0\le T\le N-M$ at fixed $L$, this is
$$
 \sum_{k=M}^{M+T-1}w_k=(c-1)\log(1+T/M)+o(1).
$$
The error is uniform because $\sum_{k\ge M} k^{-2}=O(1/M)$ and the error of the harmonic-sum integral comparison is also $O(1/M)$. Combining the upper and lower bounds, using $M/N\to1/L$ and $|G_c\cap[1,N]|\ge T$, gives
$$
 \liminf_{N\to\infty}\frac{|G_c\cap[1,N]|}{N}
 \ge (4L)^{-1/(c-1)}-1/L .
$$
The right-hand side is maximized at $L=[4(c-1)^{c-1}]^{1/(c-2)}>1$, yielding
$$
 \liminf_{N\to\infty}\frac{|G_c\cap[1,N]|}{N}
 \ge\frac{c-2}{[\,4(c-1)^{c-1}\,]^{1/(c-2)}}>0 .
$$
For example $D_k<3$ has lower natural density at least $1/16$.

A tail estimate approaches density one for large $c$. Summation by parts gives
$$
 \frac1N\sum_{k=1}^N k\log\frac{b(k+1)}{b(k)}
 =\log b(N+1)-\frac1N\sum_{k=1}^N\log b(k)
 \le1+\log4+o(1).
$$
Indeed $\log b(n)-\log n-\log\log n$ lies between $\log(1/2)-o(1)$ and $\log2+o(1)$ for large $n$. The $\log n$ terms give a gap tending to one by Stirling's formula. The $\log\log n$ terms give a gap tending to zero: the difference between the endpoint value and the summand tends uniformly to zero for $k\ge N/\log N$. For $\sqrt N\le k<N/\log N$ this difference is bounded by $\log 2+o(1)$, and the range $2\le k<\sqrt N$ contributes $o(1)$ to the average. Finite initial terms can be omitted. On bad indices $k\log(b(k+1)/b(k))\ge k w_k=c-1+o(1)$, hence
$$
 \limsup_{N\to\infty}\frac{|\{k\le N:D_k\ge c\}|}{N}
 \le\min\left(1,\frac{1+\log4}{c-1}\right)\qquad(c>1).
$$
Consequently for **every** $g(k)\to\infty$, $D_k<g(k)$ holds on a set of natural density one. For each fixed $c$, eventually $\{D_k\ge g(k)\}\subseteq\{D_k\ge c\}$; now let $c$ tend to infinity. This provides optimal bases with total cost below $g(k) h(k)/k$ at density-one indices. It leaves room for infinitely many exceptional jumps.

## Growth inputs

Davies and Illingworth, Theorem 1, bound the chromatic number of every triangle-free $n$-vertex graph above by $(2+o(1))\sqrt{n/\log n}$. Take $n=h(k)$. Summing the elementary gap $h(k+1)-h(k)\ge k+1$ for $k\ge2$ gives $h(k)\ge Ck^2$ for an absolute $C>0$. Thus $\log h(k)\ge2\log k-O(1)$, and the chromatic bound gives $h(k)\ge(1/2-o(1))k^2\log k$. [Davies–Illingworth, Theorem 1](https://arxiv.org/pdf/2107.12288)

Hefty, Horn, King and Pfender, Theorem 1.3, construct for every fixed $\varepsilon>0$ and all sufficiently large $n$ a triangle-free graph with independence number below $(1+\varepsilon)\sqrt{n\log n}$. Its chromatic number exceeds $(1+\varepsilon)^{-1}\sqrt{n/\log n}$. Fix $\delta>0$ and put $n=\lceil(2+\delta)k^2\log k\rceil$. Choose $\varepsilon$ so $2(1+\varepsilon)^2<2+\delta$. Then $\log n=(2+o(1))\log k$, so the chromatic number exceeds $k$ eventually. Single-vertex truncation produces an induced subgraph of chromatic number exactly $k$, giving the upper envelope. These applications of the primary papers are ordinary mathematics. [Hefty–Horn–King–Pfender, Theorem 1.3](https://arxiv.org/pdf/2510.19718)

## An elementary logarithmic-density alternative

A weaker result uses no external graph bound. For $k\ge1$ let $L=16k\lceil\log(2ek)+1\rceil$, $n=L^3$, $p=L^{-2}$ and $s=n/(2k)$, an integer at least two. In $G(n,p)$ the expected triangle count is at most $n^3p^3/6=n/6$. Markov bounds the probability of at least $n/2$ triangles by $1/3$. A union bound over the at most $(en/s)^s$ possible independent $s$-sets gives
$$
 \Pr(\alpha\ge s)\le \exp\{s(\log(2ek)-ps/4)\}\le e^{-s},
$$
since $s(s-1)\ge s^2/2$ and $ps/4=L/(8k)\ge\log(2ek)+1$. Both bad events are avoided with positive probability. Delete one chosen vertex per triangle. The remaining triangle-free graph has more than $n/2$ vertices and independence number below $s$, hence needs more than $k$ colours. Truncation proves $h(k)=O(k^3\log^3 k)$.

The telescope for $\log b$ from $1$ to $N$ is now at most $2\log N+O(\log\log N)$, and at least $\sum_{k\le N,D_k\ge c}w_k$ for fixed $c>1$. Since $w_k=(c-1)/k+O_c(k^{-2})$, this proves
$$
 \limsup_{N\to\infty}\frac{1}{\log N}\sum_{\substack{k\le N\\D_k\ge c}}\frac1k
 \le\min\left(1,\frac2{c-1}\right).
$$
In particular $D_k<c$ has positive lower logarithmic density for $c>3$. Using the sourced near-quadratic upper envelope in this last telescope improves the numerator from two to one. Neither density bound establishes the eventual upper ratio for every index required by R2.H2.
