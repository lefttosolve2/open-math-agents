# Superlogarithmic gaps for the least third coordinate

Write $Z(n)$ for the smallest nonnegative $z$ in a representation $n=x^2+y^2+125z^2$. There are arbitrarily large primes $p\equiv7\pmod8$ for which
$$
Z(p)\gg \log p\,
\sqrt{\frac{\log\log p}{\log\log\log p}}.
$$
In particular, $Z(p)/\log p$ is unbounded. The same estimate holds along a sequence of explicitly constructed represented integers. All logarithms are natural. The finite obstruction and its two signs are checked in Lean. The estimates on the size of its modulus and the prime conclusion are proved below using published analytic results. [Finite obstruction](SparseCoordinateCover.lean)

## One prime per odd coordinate

Take $N=2^j$, $j\ge1$. For every odd $0<z<N$, put
$$
R_z=N^2-z^2=(N-z)(N+z).
$$
The factors are positive, odd, and coprime, since their sum is $2N$. The product is $3\bmod4$. Let $p_z$ be the least prime $3\bmod4$ for which $v_{p_z}(R_z)$ is odd. Such a prime exists by factoring $R_z$ modulo 4. Each $p_z$ divides one of the two factors, so $p_z<2N$. Put $P_N=\{p_z:0<z<N,\ z\text{ odd}\}$ and
$$
D_N=\prod_{p\in P_N}p^{1+\lfloor\log(N^2)/\log p\rfloor}.
$$
Each selected prime costs at most $\log(2N)+2\log N$ in $\log D_N$, independently of how many coordinates select it. The modulus preserves the chosen odd valuation because $0<R_z<N^2$. [Lean selection and covering lemma](SparseCoordinateCover.lean)

## Why the number of large selected primes is small

There is a short proof of $\log D_N=o(N)$ using only the prime number theorem in fixed progressions. Fix $0<\varepsilon<1$. The primes at most $\varepsilon N$ cost $O(\varepsilon N)$ for all sufficiently large $N$, with an absolute implied constant. If $p=p_z>\varepsilon N$, one of the factors is $hp$ for $1\le h<2/\varepsilon$ and the other is $2N-hp$. For fixed $h$, choose any finite set $S$ of primes $r\equiv3\pmod4$ with $r\nmid h$. Once $N$ is large, all $r\in S$ are smaller than $p$. We cannot have $v_r(2N-hp)=1$, because the factors are coprime and $p_z$ was chosen least.

Of the $r(r-1)$ reduced classes for $p$ modulo $r^2$, exactly $r-1$ satisfy $v_r(2N-hp)=1$. The root of $hp\equiv2N\pmod r$ is a unit and has exactly one lift solving the congruence modulo $r^2$. By the Chinese remainder theorem, the surviving fraction of reduced classes modulo $\prod_{r\in S}r^2$ is $\prod_{r\in S}(1-1/r)$. For this fixed modulus the prime number theorem is uniform over its finitely many residue classes, even though the surviving classes depend on $N$. Hence, after dividing the number of possible $p\le 2N/h$ by $N/\log N$, its limit superior is at most $(2/h)\prod_{r\in S}(1-1/r)$. The reciprocal sum of primes $3\bmod4$ diverges, so this upper bound can be made arbitrarily small. Sum over the finitely many $h$. The large selected primes cost $o_\varepsilon(N)$. Now let $\varepsilon$ decrease to zero. [Bennett, Martin, O’Bryant and Rechnitzer, Theorem 1.3](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf) · [Exact local survivor fraction in Lean](CompanionSieve.lean)

## A quantitative bound for the modulus

For all sufficiently large $N$, set $H=\log N$, $W=(\log N)^4$, $T=N^{1/100}$. Primes $p_z\le N/H$ cost $O(N/H)$ by the ordinary prime number theorem. For each $p=p_z>N/H$, write one factor as $hp$ with $h\le2H$, so $p\le X=2N/h$. In particular $p>T$ and $p>h$. The odd cofactor $h$ is a sum of two squares. Every prime dividing $h$ is smaller than $p$, and its valuation in $h$ equals its valuation in $R_z$, since the two factors are coprime and $p\nmid h$. Every inert prime therefore has even valuation in $h$. [Lean cofactor lemma](CompanionSieve.lean)

Let $b=2N-hp$ be the companion factor. Let $d$ be the product of the distinct inert primes $r\le T$ dividing $b$, taking $d=1$ for an empty product. Each such $r<p_z$ has even valuation in $b$, so $d^2\mid b$. Also $d$ is coprime to $h$, since any common prime would divide $2N$. If $d>W$, sum over all integers $W<d\le\sqrt{2N}$ coprime to $h$. Each prescribes one class for $p\bmod d^2$, giving $O(X/W+\sqrt N)$ possibilities per $h$.

Now fix $d\le W$. The primes under consideration are $p=b_0+d^2m$, where $b_0$ is the solution of $hb_0\equiv2N\pmod{d^2}$ and $m$ ranges over an interval of length $Y\asymp X/d^2$. This length is $\gg N/(\log N)^9$ uniformly. For each prime $r\le T$ not dividing $d$, the condition $p>T$ forbids one class of $m\bmod r$. For inert $r\nmid hd$ a second class is forbidden, since $r\nmid 2N-hp$ by the definition of $d$. The two classes are distinct because $r\nmid2N$. Use $\omega(r)=0$ for $r\mid d$, $\omega(r)=2$ for inert $r\nmid hd$, and $\omega(r)=1$ for the other primes $r\le T$.

The large sieve bounds the number of remaining $m$ by
$$
\ll Y\left(\sum_{j\le\sqrt Y\atop j\mid\prod_{r\le T}r}
                     \prod_{r\mid j}\frac{\omega(r)}{r-\omega(r)}\right)^{-1}.
$$
This is Corollary 1 of Montgomery and Vaughan with sieve level $\sqrt Y$. Each term in their denominator has weight at least a constant times $1/Y$ up to that level. Using any known subset of the omitted classes gives an upper bound by monotonicity. [Montgomery and Vaughan, *The large sieve*, Corollary 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=2)

The unrestricted sum over squarefree $j\mid\prod_{r\le T}r$ is $\prod_{r\le T}(1-\omega(r)/r)^{-1}$. Normalizing its summands to a probability measure includes each $r$ independently with probability $\omega(r)/r$. The expected value of $\log j$ is at most $2\sum_{r\le T}(\log r)/r\le3\log T$ for large $N$, by partial summation and the ordinary prime number theorem. Markov's inequality puts at least half the weight on $j\le\sqrt Y$, since $6\log T/\log Y<1/2$. The count is therefore $\ll Y\prod_{r\le T}(1-\omega(r)/r)$.

Put $\lambda(k)=\prod_{r\mid k,\ r\text{ odd prime}}(1-2/r)^{-1}$. With one omitted class at all primes and a second at inert primes, the product is $\ll(\log T)^{-3/2}$. Indeed, the ordinary Mertens product supplies the first power, and on inert primes $(1-2/r)/(1-1/r)\le1-1/r$ supplies the remaining half power. At the odd primes dividing $h$ or $d$, the loss is at most $\lambda(h)\lambda(d)$. Thus the count for the pair $(h,d)$ is
$$
\ll \frac{X\lambda(h)\lambda(d)}{d^2(\log N)^{3/2}}.
$$
[Williams, Mertens’ theorem for arithmetic progressions, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

We have $\sum_{d\ge1}\lambda(d)/d^2<\infty$, since every odd prime contributes an Euler factor $1+\lambda(r)/(r^2-1)=1+O(r^{-2})$. The analogous harmonic sum over the allowed cofactors satisfies
$$
\sum_{h\le2H\atop h\text{ odd sum of two squares}}\frac{\lambda(h)}{h}\ll\sqrt{\log H}.
$$
To see this, extend to the Euler product on odd primes up to $2H$. The inert factors are $1+\lambda(r)/(r^2-1)$. The split factors are $1+\lambda(r)/(r-1)=(1-1/r)^{-1}(1+O(r^{-2}))$. Their product has order $\sqrt{\log H}$ by Mertens’ theorem in the progression $1\bmod4$. [Williams, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

Sum over $d$ and the allowed $h$. For the large-$d$ error the ordinary harmonic sum $\sum_{h\le2H}1/h\ll\log(2H)$ suffices. Each selected prime occurs in at least one of the counts and costs $O(\log N)$ in $\log D_N$. Consequently
$$
\log D_N\ll \frac{N}{H}+\log N\left(\frac{N\log(2H)}{W}+H\sqrt N+
\frac{N\sqrt{\log H}}{(\log N)^{3/2}}\right)
\ll N\sqrt{\frac{\log\log N}{\log N}}.
$$

## Represented integers, primes and positive square shifts

Write $D=D_N$. The integer $n=2D^2+125(N+D)^2$ is represented, is $7\bmod8$, and is congruent to $125N^2\bmod D$. Every representation has odd $z$. For any odd $z<N$, the residual $n-125z^2$ is congruent to $125R_z\bmod D$. Since $p_z\ne5$, it has the chosen odd valuation whenever it is a sum of squares, a contradiction. Thus $Z(n)\ge N$, and $\log n\ll\log N+\log D$.

For primes, use the reduced class
$$
p\equiv125N^2\pmod D,\qquad p\equiv-1\pmod{128N^2}.
$$
All prime divisors of $D$ are $3\bmod4$, so the first residue is a unit and the moduli are coprime. Linnik’s theorem gives a prime in this class whose logarithm is $O(\log N+\log D)$. Also $p\ge128N^2-1$, so these primes tend to infinity. Moroz proves that every sufficiently large prime $7\bmod8$ is represented by the indicated form. The same exclusion gives $Z(p)\ge N$. For either input $u=n,p$, the function $f(t)=\sqrt{\log t/\log\log t}$ is eventually increasing. We have $N\gg\log u\,f(N)$ and $N\gg\log u$, hence $f(N)\gg f(\log u)$. This gives the stated lower bound. [Xylouris, Theorem 1.1](https://www.impan.pl/shop/publication/transaction/download/product/83078) · [Moroz, Theorem 2 and Remark 2](https://www.numdam.org/item/AST_1992__209__275_0.pdf#page=3)

The opposite sign gives positive integers $y\to\infty$ for which none of $y+z^2$, $0\le z<N$, is a sum of two squares and $N/\log y\to\infty$. Take $y=(4N^2+3)D^2-N^2$. Then $y>N^2$, $y\equiv3\pmod4$, and $\log y\ll\log N+\log D$. Even $z$ give $3\bmod4$. For odd $z$, the congruence $y+z^2\equiv-R_z\pmod D$ preserves the same odd valuation. The quantitative bound for $D$ applies here too. Taking $x_j=N-1$ gives the degree-two case of Conjecture 1(2) as formulated by Dietmann, Elsholtz, Kalmynin, Konyagin and Maynard. Their conjecture also includes other prime degrees and degree one. [Conjecture 1(2), p. 5](https://www.math.tugraz.at/~elsholtz/WWW/papers/papers77large54.pdf#page=5) · [Lean proof for positive shifts](SparseCoordinateCover.lean)

The starting point for the positive square shifts can itself be prime. Completing the square also gives the quantitative bound along every fixed monic quadratic polynomial. [Prime starting points and quadratic shifts](PrimeSquareShifts.md)
