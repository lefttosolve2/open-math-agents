# The limiting density of sixfold vertices

Let $M(n)$ be the largest number of points at which six tile corners meet in a perfect dissection of an equilateral triangle into $n$ equilateral triangles. Perfection means that no two tiles are translates. Side lengths may be arbitrary positive real numbers. All orders $n\ge15$ admit a perfect dissection, and the maximum can be attained using integer side lengths. [Extremal count](SixfoldExtrema.lean)

There is a constant $\rho$ such that

$$
\lim_{n\to\infty}\frac{M(n)}{n}=\rho
=\sup_{m\ge15}\frac{M(m)}{m-1},
\qquad \frac{2}{31}\le\rho\le\frac{1}{6}.
$$

If $N(k)$ is the least order that admits at least $k>0$ sixfold vertices, then $N(k)/k\to1/\rho$. The reciprocal lies between $6$ and $31/2$. The value of $\rho$ remains open. [Limit theorems](AsymptoticSixfoldDensity.lean)

## Replacing a smallest tile preserves all the marked points

Choose a smallest tile in an optimal $a$-tile dissection. Fit a scaled copy of an optimal $b$-tile dissection into it. Every inserted tile is strictly smaller than the removed tile, so none is a translate of any retained tile. A sixfold corner of the outer dissection survives even when it is a corner of the removed tile. At least one inserted tile covers that corner, and the corner is an extreme point of every inserted tile that contains it. Each inner sixfold vertex lies strictly inside the removed tile. That separates it from all the outer sixfold vertices. Consequently

$$
M(a+b-1)\ge M(a)+M(b)\qquad (a,b\ge15).
$$

This inequality applies to an optimal dissection at each order regardless of the orientation of its smallest tile. [Geometric gluing](MarkedTableGluing.lean)

## Why every tile count approaches the same density

Fix an order $m\ge15$. For each $n\ge15$, write $n=q(m-1)+r$ with $15\le r<15+(m-1)$. Starting with an $r$-tile dissection, perform $q$ replacements using the $m$-tile dissection. The result has at least $qM(m)$ sixfold vertices. Dividing by $n$ and taking the lower limit gives at least $M(m)/(m-1)$. Taking the supremum over $m$ gives the stated lower limit. The upper limit is bounded by the same supremum from its definition. [Limit argument](SixfoldDensityLimit.lean)

For each $j\ge0$, a nested construction gives at least $1+2j$ distinct sixfold vertices in $46+31j$ tiles. Each step preserves the inner marks and creates two more. The ratio $(1+2j)/(46+31j)$ tends to $2/31$, so the common limiting density is at least $2/31$. The count of full shared edges gives $6M(n)+12\le n$, hence $\rho\le1/6$. [31-tile construction](AlternatingShellDensity.lean) · [Progression bound](SixfoldDensityWitness.lean) · [Upper bound](PerfectSixfoldVertexCount.lean)

A side-248 starting layout with 22 tiles yields at least $2j$ sixfold vertices with $22+31j$ tiles. Inserting a dissection with one or two marked vertices yields the finite bound $M(n)\ge\lfloor(2n-70)/31\rfloor$ at every order $n\ge15$. The earlier bound $M(n)\ge\lfloor(n-15)/16\rfloor$ is also useful at smaller orders. [22-tile layout](AlternatingShellSeed.lean) · [All-orders proof](AlternatingShellSpectrum.lean) · [Paired construction](PairedSixfoldSpectrum.lean)

At the first order $N=N(k)$ admitting $k$ sixfold vertices, $M(N-1)<k\le M(N)$ for all sufficiently large $k$. Both neighboring maxima divided by $N$ tend to $\rho>0$, which proves the reciprocal limit. [Least order](LeastSixfoldOrder.lean)
