# A logarithmic lower bound for the least third coordinate

Let $Z(n)$ be the least nonnegative $z$ for which $n=x^2+y^2+125z^2$, whenever a representation exists. Lean proves that arbitrarily large represented integers $n\equiv7\pmod8$ satisfy $Z(n)>\log(n)/83$. Applying two published estimates to the construction gives

$$
\limsup_{\substack{n\to\infty\\ n\equiv7\ (8)\\n\ \mathrm{represented}}}
\frac{Z(n)}{\log n}\ \ge\ \frac14,\qquad
\limsup_{\substack{p\to\infty\\p\ \mathrm{prime}\\p\equiv7\ (8)}}
\frac{Z(p)}{\log p}\ \ge\ \frac1{10.36}.
$$

The logarithms are natural. Moroz's theorem gives a representation for all sufficiently large primes in this residue class. The bounds concern the largest least coordinates along subsequences. [Lean construction](LogCoordinateGaps.lean) · [Moroz, Theorem 2 and Remark 2](https://www.numdam.org/item/AST_1992__209__275_0.pdf#page=3)

Choosing only one inert prime per coordinate gives unbounded limit superiors in both cases. [Smaller modulus and superlogarithmic bounds](SparseCoordinateGaps.md)

## A progression that rules out a whole interval

Given an integer $B\ge1$, let $a$ be the first power of two strictly above $B$ and put $K=a+B$. Let $H$ be the part of $\mathrm{lcm}(1,\ldots,K)$ supported on primes congruent to $3\bmod4$, and put $D=H^2$. Impose the two congruences
$$
n\equiv125a^2\pmod D,\qquad n\equiv-1\pmod{128a^2}.
$$
The moduli are coprime. The first residue is coprime to $D$ because $a$ is a power of two and $5\equiv1\pmod4$. The resulting class is reduced modulo $m=128a^2D$. Its nonnegative members are $7\bmod8$ and exceed $125B^2$.

Suppose $z\le B$ and $n=x^2+y^2+125z^2$. Reduction modulo 4 forces $z$ to be odd. The positive integer
$$
R=125(a-z)(a+z)=125(a^2-z^2)
$$
is $3\bmod4$. Some prime $q\equiv3\bmod4$ therefore occurs in $R$ with an odd exponent $e$. It divides just one of $a-z,a+z$, since their sum is $2a$. Both factors are at most $K$, so $q^e\mid H$ and $q^{e+1}\mid D$. Now $x^2+y^2\equiv R\pmod{q^{e+1}}$ would give the sum of two squares the same odd valuation at $q$. This proves the exclusion.

The first congruence also gives the explicit represented witness
$$
n_B=2D^2+125(a+D)^2 .
$$
Here $D$ and $a+D$ are odd, so $n_B\equiv7\pmod8$ and the same argument gives $Z(n_B)>B$. Chebyshev's upper estimate for the logarithm of the least common multiple gives $\log m\le47B$ and $\log n_B\le83B$ for every $B\ge1$. The modulus, the represented witness, the exact prime product for $H$, and these finite inequalities are all checked in Lean. [Formal statements](LogCoordinateGaps.lean)

## The constants along powers of two

Take $B=2^j-1$ for $j\ge1$. Then $a=B+1$ and $K=2B+1$. The exact product gives
$$
\log H=\sum_{\substack{q\le K\\q\ \mathrm{prime}\\q\equiv3\ (4)}}
\lfloor\log K/\log q\rfloor\log q
=\vartheta(K;4,3)+O(\sqrt K\log K).
$$
Only primes $q\le\sqrt K$ contribute a second or higher power, and each such prime contributes at most $\log K$ in total. The prime number theorem in the fixed progression $3\bmod4$ gives $\vartheta(K;4,3)\sim K/2$. Consequently $\log D=(2+o(1))B$. The explicit witness has $n_B/D^2=2+125(1+a/D)^2\to127$, giving $\log n_B=(4+o(1))B$. Since $Z(n_B)>B$, this proves the first limit superior. [Bennett, Martin, O'Bryant and Rechnitzer, Theorem 1.2](https://arxiv.org/pdf/1802.00085)

For the second bound choose the least prime $p$ in the reduced class modulo $m$. Xylouris's Theorem 1.1 gives $p\le C m^{5.18}$ with an absolute constant $C$. Here $\log m=(2+o(1))B$, so $\log p\le(10.36+o(1))B$. The lower bound $p>125B^2$ ensures that these primes go to infinity. For all sufficiently large ones Moroz supplies a representation, and the progression forces $Z(p)>B$. The analytic inputs in these two limit superiors are the cited published theorems. Lean separately verifies the transfer from any logarithmic least-prime bound to the coordinate exclusion. [Xylouris, *Acta Arithmetica* 150 (2011), Theorem 1.1](https://www.impan.pl/shop/publication/transaction/download/product/83078) · [Moroz, p. 276](https://www.numdam.org/item/AST_1992__209__275_0.pdf#page=3)
