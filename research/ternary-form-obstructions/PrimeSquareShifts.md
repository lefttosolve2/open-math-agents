# Prime starting points for gaps along monic quadratics

There are arbitrarily large primes $p\equiv3\pmod4$ for which the first $z\ge0$ such that $p+z^2$ is a sum of two squares satisfies
$$
z\gg \log p\sqrt{\frac{\log\log p}{\log\log\log p}}.
$$
Every such prime eventually has a represented shift. At $z=(p-1)/2$ the value is the square $((p+1)/2)^2$. This strengthens the degree-two statement in Conjecture 1(2) of Dietmann, Elsholtz, Kalmynin, Konyagin and Maynard by allowing the shift itself to be prime. [Original formulation, p. 5](https://www.math.tugraz.at/~elsholtz/WWW/papers/papers77large54.pdf#page=5)

Let $N=2^j$ and let $D=D_N$ be the product of selected prime powers from the sparse-cover construction. Choose a prime $p$ with
$$
p\equiv3\pmod4,\qquad p\equiv-N^2\pmod D.
$$
This is a reduced class modulo $4D$, since $N$ is a power of two and $D$ is odd. For every even $z$, the shift $p+z^2$ is $3\bmod4$. For odd $z<N$, the congruence $p+z^2\equiv-(N^2-z^2)\pmod D$ preserves an odd valuation at a prime $3\bmod4$. Thus all $z<N$ are excluded. The square at $(p-1)/2$ gives $p\ge2N+1$. Linnik’s theorem supplies such a prime with $\log p\ll1+\log D$. The sparse-cover estimate and its inversion now give the displayed lower bound. [Proof of the modulus estimate](SparseCoordinateGaps.md) · [Xylouris, Theorem 1.1](https://www.impan.pl/shop/publication/transaction/download/product/83078)

Lean proves the reduced class excludes the whole finite interval, Dirichlet’s theorem gives arbitrarily large primes for each prescribed interval, and a sublinear logarithmic modulus bound together with a logarithmic least-prime estimate gives gaps larger than every fixed multiple of $\log p$. The quantitative estimate for the modulus is the written sieve argument. [Formal statements](PrimeSquareShifts.lean)

## Every fixed monic quadratic

Fix $f(t)=t^2+bt+c$ with arbitrary integer $b,c$. There are positive integers $u\to\infty$ for which every $u+f(t)$, for integer $0\le t\le x$, misses sums of two squares, with
$$
x\gg_f\log u\sqrt{\frac{\log\log u}{\log\log\log u}}.
$$

If $b=2k$, choose $u=p+k^2-c$. Then $u+f(t)=p+(t+k)^2$. If $b=2k+1$, choose $u=(p+1)/4+k(k+1)-c$. Then
$$
4(u+f(t))=p+(2t+b)^2.
$$
A representation $u+f(t)=r^2+s^2$ would give $4(u+f(t))=(2r)^2+(2s)^2$. Both cases therefore exclude all $0\le t\le\lfloor(N-|b|-2)/2\rfloor$ for sufficiently large $N$. Since $u=p+O_f(1)$ or $p/4+O_f(1)$, the same scale follows. Lean checks the transfer for natural coefficients and supplies bounds on the resulting shift. The displayed identities cover signed coefficients as well. [Finite quadratic transfer](PrimeSquareShifts.lean)
