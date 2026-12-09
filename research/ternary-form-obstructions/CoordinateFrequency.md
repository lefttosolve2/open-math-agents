# How frequently does a small third coordinate suffice?

For the form $x^2+y^2+125z^2$, a search through a fixed set of third coordinates succeeds on a fraction tending to zero of the integers congruent to 7 modulo 8. The search bound can even grow with the input. If $K$ is the Landau–Ramanujan constant, at least half of this residue class, in the limit inferior through $X$, requires a third coordinate larger than $\sqrt{\log X}/(2K)$. Only finitely many integers in this class have no representation at all, by Moroz. [Moroz, Theorem 2 and Remark 2](https://www.numdam.org/item/AST_1992__209__275_0.pdf#page=3)

Let $S(Y)$ count integers in $[0,Y]$ represented by two squares, and let $S_o(Y)$ count only the odd ones. A number is a sum of two squares exactly when its double is, so

$$
 S_o(Y)=S(Y)-S(\lfloor Y/2\rfloor).
$$

Let $A(X,H)$ count $n\le X$ in the residue class $7\pmod 8$ represented with $z\le H$. Reducing the equation modulo 4 shows that all three coordinates are odd. The half-residual $(n-125z^2)/2$ is an odd sum of two squares through $X/2$. For fixed $z$ each half-residual gives at most one $n$. Thus

$$
 A(X,H)\le \left\lfloor\frac{H+1}2\right\rfloor S_o(\lfloor X/2\rfloor).
$$

Lean checks both this inequality and the exact identity for $S_o$. [Finite counting lemmas](SmallCoordinateCount.lean)

Landau’s theorem gives $S(Y)\sim KY/\sqrt{\log Y}$, so $S_o(\lfloor X/2\rfloor)\sim KX/(4\sqrt{\log X})$. There are $X/8+O(1)$ integers in the residue class through $X$. Consequently, for each fixed real $c>0$,

$$
 \limsup_{X\to\infty}
 \frac{A(X,\lfloor c\sqrt{\log X}\rfloor)}
      {\#\{n\le X:n\equiv7\pmod8\}} \le \min(1,Kc).
$$

Taking $c=1/(2K)$ gives the stated half. Every search bound $H(X)=o(\sqrt{\log X})$ succeeds on a fraction tending to zero. The growing-bound statements here use the published Landau asymptotic and the Lean finite counts. [Landau’s asymptotic and the constant, Brink–Moree–Osburn, §1](https://arxiv.org/pdf/1003.1094)

## A growing cutoff on prime inputs

The same scale also applies when the inputs themselves must be prime. For $B\ge1$ and $X$ sufficiently large, the number of primes $q\le X$, $q\equiv7\pmod8$, with a representation at $z\le B$ is

$$
 \ll \frac{BX}{(\log X)^{3/2}}.
$$

The implied constant is independent of $B$. As the residue class contains asymptotically $X/(4\log X)$ primes, the relative fraction tends to zero whenever $B=o(\sqrt{\log X})$. Moroz's theorem then implies that a fraction tending to one of these primes is represented and requires a larger third coordinate. [Prime number theorem in progressions, Bennett–Martin–O’Bryant–Rechnitzer](https://arxiv.org/abs/1802.00085) · [Moroz, p. 276](https://www.numdam.org/item/AST_1992__209__275_0.pdf#page=3)

Fix $1\le z\le B$ and write $a=125z^2$. At every sieving prime $p$, remove the $p$ lifts of $0\pmod p$ modulo $p^2$. At primes $p\equiv3\pmod4$ with $p\nmid a$, also remove $a+jp\pmod{p^2}$ for $1\le j<p$. These $p-1$ additional classes are disjoint from the first $p$ and exclude precisely a valuation of one in $n-a$. Every represented prime larger than the sieving limit survives. The coordinate zero cannot represent any input congruent to 7 modulo 8. Lean checks the count of forbidden unit classes and their product over any prescribed finite set of such primes. [Unit-class certificates](PrimeUnitObstructions.lean)

The local surviving fraction is $(1-1/p)^2$ at primes with the extra removal and $1-1/p$ elsewhere. The sieve dimension is at most two with absolute constants, since deleting fewer classes only decreases the inverse local products. For each squarefree $d$, the CRT intersection of removed classes modulo $d^2$ has at most $d2^{\omega(d)}$ classes. Thus the interval discrepancy at $d$ is at most $d2^{\omega(d)}$. Summed to $D=X^{1/3}$ this is $O(D^2(1+\log D))$, using $2^{\omega(d)}\le\tau(d)$.

Set $y=D^{1/s}$ for a sufficiently large fixed $s$. The upper-bound fundamental lemma bounds the survivors by a constant times $X$ times the local surviving product through $y$, plus the preceding error. Mertens' theorems for all primes and for $3\pmod4$ bound that product by

$$
 \frac{1}{(\log y)^{3/2}}
 \prod_{p\mid z}(1-1/p)^{-1}
 =\frac{z/\varphi(z)}{(\log y)^{3/2}}
$$

up to an absolute factor. Only primes dividing $z$ can lose an extra removal, since 5 is 1 modulo 4. [Fundamental lemma, Corollary 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/) · [Williams, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

Finally $\sum_{z\le B}z/\varphi(z)\ll B$. Indeed, expand the product for $z/\varphi(z)$ over its squarefree divisors $d$ and count multiples of $d$. The resulting constant is bounded by $\prod_p(1+1/(p(p-1)))<\infty$. Sum the sieve bounds over the positive coordinates and count the primes $q\le y$ just once. Their contribution is at most $X^{1/3}$, absorbed by the displayed bound for $B\ge1$. The resulting inequality is the displayed prime count. This growing-cutoff estimate uses the cited analytic sieve.
