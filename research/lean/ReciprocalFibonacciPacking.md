# Fibonacci divisors in reciprocal square rows

A unitary-perfect candidate is a positive integer $N$ satisfying $\prod_{\ell^e\parallel N}(\ell^e+1)=2N$. Write $a=v_2(N)$. A prime $\ell$ *supplies* an odd prime $q$ when $q\mid\ell^{v_\ell(N)}+1$. A prime of exponent one in $N$ is *simple*, and one of exponent at least two is *repeated*. An odd prime divisor of $2^a+1$ is a *binary seed*.

Erdős problem 1052 asks whether there are only finitely many unitary-perfect numbers. The full distinct-donor branch has at most 57 repeated odd prime bases, including two distinct bounded primes $x<y$ called donors. The named simple primes are $3,5,7,19,31,223,607,3967,8191,19423,2x-1,2y-1$. The other simple odd primes that are not binary seeds are the *exterior nonseeds*. Assume that exactly one such prime $q$ exceeds $2^{\lfloor a^{1/59}\rfloor}$. [Problem statement](https://www.erdosproblems.com/1052)

The estimate uses two inputs from the prior branch reductions, which can equivalently be taken as explicit hypotheses here. For sufficiently large $a$, the exceptional prime satisfies $q\equiv3\pmod4$, and the logarithms of the repeated prime powers under consideration are bounded above by $Ca$ for a fixed $C$. The arguments below only use this height bound for the two specified square rows. The donor and cardinality hypotheses are also inputs.

Fix $\kappa>0$. Suppose two distinct repeated primes $p<t$ both have exponent two in $N$, satisfy $t\mid p^2+1$ and $p\mid t^2+1$, and obey $\log_2 p\ge\kappa a$. They have the form $p=F_i,\ t=F_{i+2}$. Set $m=i-2,\ n'=i+4$ and let $D_Y(h)$ count positive divisors of $h$ at most $Y$. For every fixed $0<\delta<2/59$ and all sufficiently large $a$,

$$
D_{a^\delta}(m)+D_{a^\delta}(n')\le53. \tag{1}
$$

The same divisor count holds with the larger cutoff $Y=a^{2/59}(\log a)^3$. In particular $\Omega(m)+\Omega(n^\prime)\le769$, where $\Omega$ counts prime factors with multiplicity. Each counted divisor $k$ forces a different odd repeated prime with Fibonacci rank of apparition $j=m/k$ or $j=n'/k$. That prime is at least $j-1$ and is 1 modulo 4. The large-$a$ threshold can depend on $\kappa,\delta$ and the fixed bounds in the assumptions. If the total reaches 54, four distinct small repeated primes divide the Fibonacci numbers at their respective first ranks to exponents at least a constant times $a^{57/118}$. The full distinct-donor branch also excludes 17, which rules out the equality profile at 769 and sharpens the total to 768. The unrestricted exponent bound remains open. [Prime residue refinement](FibonacciResidueRecipients.md)

## Weights available to the two square rows

For coprime positive integers $x<y$ with $x\mid y^2+1$ and $y\mid x^2+1$, replace $(x,y)$ by $((x^2+1)/y,x)$. The two divisibilities persist because $y$ is invertible modulo $x$. For $x>1$ the new first entry is smaller than $x$. The integer $(x^2+y^2+1)/(xy)$ is invariant, and at $x=1$ one has $y=1$ or $2$, giving invariant 3. Reversing the descent gives the recurrence $x_{j+1}=3x_j-x_{j-1}$ starting from $1,1$. These are the Fibonacci numbers at successive odd indices beginning with $F_{-1}=F_1=1$. Consequently $p=F_i$ and $t=F_{i+2}$. For large $a$ both positive indices are prime. Any composite odd index has a proper divisor at least 3 and the corresponding smaller Fibonacci number is a nontrivial divisor. Thus $i\equiv5\pmod6$, and the recurrence gives

$$
      (p^2+1)/t=F_m,\qquad (t^2+1)/p=F_{n'} .
$$

The assumed component-height bound and Binet’s formula give $m,n^\prime\asymp a$, with constants depending on the fixed height bounds. The Fibonacci gcd identity gives $\gcd(F_m,F_{n^\prime})=F_{\gcd(m,n^\prime)}=F_3=2$. Neither p nor t divides either cofactor, because each of i and i+2 is coprime to each of m and n′. Every odd prime divisor of either cofactor is 1 modulo 4 because the corresponding square is $-1$ in its residue field. The exceptional nonseed is 3 modulo 4 for sufficiently large a, by hypothesis.

Put $L=\lfloor a^{1/59}\rfloor$. The unitary-perfect identity implies that each simple odd prime has exactly one supplier and occurs to the first power in that numerator. A simple odd prime directly supplied by either square row cannot be a binary seed. It is bounded by $2^L$ for large a, since the bounded named primes are below that cutoff and the exceptional nonseed does not divide these rows. Start a descending chain at each such direct child x. At a current vertex h, choose any simple odd divisor of h+1 if one exists. It is smaller than h. Distinct roots give distinct terminal vertices, because each simple vertex has one supplier and the starting vertices have repeated suppliers. Every terminal z has z+1 supported on 2 and the at most 57 odd repeated primes. The two bases p,t exceed $2^L+1$, so neither can occur. With at most 56 available exponents, including the exponent of 2, there are $O((1+L)^{56})$ possible z. A root costs at most $L\log 2$. Thus the total log weight of all simple odd factors in both square rows is

$$
                          W=O((1+L)^{57})=O(a^{57/59}).                       \tag{2}
$$
This count is uniform over the other repeated primes. The exceptional nonseed is absent by its residue. The factor 2 cannot appear in the large primitive directions, and the two named donors are bounded repeated bases.

## A distinct recipient for every large complementary index

Let $\alpha=(1+\sqrt5)/2$ and $\beta=(1-\sqrt5)/2$. For $j>2$ the homogeneous cyclotomic factor $H_j=\Phi_j(\alpha,\beta)$ is an integer and divides $F_j$. The roots are algebraic units and α−β = √5. For any j dividing m or n′, factorization of $\alpha^m-\beta^m$ or $\alpha^{n^\prime}-\beta^{n^\prime}$ shows that $H_j$ divides the corresponding cofactor. For large j, $\log|H_j|\ge\frac12\varphi(j)\log\alpha$, and $\varphi(j)\gg j/\log\log j$. The part of $H_j$ supported on primes dividing j has log weight at most $\log j$. Only the largest prime factor of $j/\gcd(j,3)$ can occur, and its exponent is at most one. These statements apply because (α+β)² = 1 and αβ = −1. [Stewart, Lemmas 2.1 and 4.2 and equation (5.5)](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s11511-013-0105-y.pdf)

For each k in (1) take j = m/k or n′/k. Then $j\gg a^{1-\delta}$. Its cyclotomic factor has log weight $\gg a^{1-\delta}/\log\log a$, which exceeds (2) plus $O(\log a)$, uniformly in k. Thus $H_j$ has an odd repeated prime factor b coprime to j. Stewart’s Lemma 2.1 gives b ≡ ±1 (mod j), hence b ≥ $j-1$. In particular b > 5 for large a. In the residue field of any prime of ℚ(√5) above b, α/β is a root of $\Phi_j$. Its order is exactly j, since b does not divide j and Xʲ−1 has no repeated roots in this characteristic. Also b divides $F_h$ exactly when this element raised to h is 1, because β and √5 are units there. The rank j is therefore uniquely determined by b.

Consequently different k on the same side cannot use the same b. A common prime on opposite sides would divide 2 by the exact Fibonacci gcd. Of at most 57 odd repeated bases, the two bounded donors are too small, and p,t divide neither cofactor. This leaves at most 53 possible recipients across both sides combined. This proves (1). All odd recipients divide one of the original square-plus-one rows and so are 1 modulo 4.

The cutoff can be increased at the endpoint. Both indices are multiples of 3, so the preceding result with any fixed $\delta\in(0,2/59)$ supplies four different additional repeated bases by taking $k=1,3$ on both sides. Each base is at least $ca$ for a fixed $c>0$ because its rank is either a whole index or a third of one. In the terminal count each of those four bases allows at most $O(1+L/\log a)=O(L/\log a)$ exponent choices, including zero. This estimate also holds when the base is too large to appear. Thus $W=O(a^{57/59}/(\log a)^4)$. With $Y=a^{2/59}(\log a)^3$, all the complementary indices satisfy $j\gg a^{57/59}/(\log a)^3$. The lower bound for $\log|H_j|$ exceeds the sharpened $W$ by a factor tending to infinity, since $\log a/\log\log a\to\infty$. The same assignment gives $D_Y(m)+D_Y(n^\prime)\le53$ for this $Y$.

## Bounded prime-factor multiplicity

For positive integers $M,B$ with $M\le Y^B$, one has $\Omega(M)<B D_Y(M)$. In any block of $D_Y(M)$ prime factors from a factorization of M, the block product must exceed Y. Otherwise its successive partial products from 1 through the full product give $D_Y(M)+1$ different divisors of M below or equal to Y. If there were B disjoint such blocks, multiplying their products would exceed $Y^B\ge M$. The argument includes repeated primes and $M=1$.

Choose $1/30<\delta<2/59$ and $Y=\lfloor a^\delta\rfloor$. Since $m,n^\prime=O(a)$, both are at most $Y^{30}$ eventually. Apply the strict block bound to m and n′ and add. Equation (1) yields $\Omega(m)+\Omega(n^\prime)\le30\cdot53-2=1588$.

Both indices are odd multiples of 3, which improves 1,588 to **781**. Write the two indices as $3^{e_j}h_j$ with $3\nmid h_j$ and $e_j\ge1$. Eventually $Y\ge3^{52}$. If either $e_j\ge51$, the 52 divisors $1,3,\ldots,3^{51}$ on that side and $1,3$ on the other contradict (1). Thus $e_j\le50$. Let $Z=\lfloor Y/3^{50}\rfloor$ and put $t_j=D_Z(h_j)\ge1$. All $(e_j+1)t_j$ products $3^u d$, with $0\le u\le e_j$ and $d\mid h_j,\ d\le Z$, are distinct divisors at most $Y$. Consequently

$$
(e_1+1)t_1+(e_2+1)t_2\le53.
$$

For $T=t_1+t_2$, this gives $T\le26$ and $(e_1-1)+(e_2-1)\le53-2T$. Both $h_j\le Z^{30}$ eventually, so the block inequality gives $\Omega(h_j)\le 30t_j-1$. Adding the 3-adic factors proves $\Omega(m)+\Omega(n')\le 28T+53\le781$.

Put $z=a^{\delta/6}$. Six different primes $\le z$ dividing either index would give 64 divisors $\le a^\delta$. If both indices had at least five such primes, they would give at least 32+32 divisors. Therefore the two lists have at most nine entries in total. They both contain 3, and their indices have gcd 3. At most seven distinct primes different from 3 and at most z divide their product.

## The endpoint bound and its equality case

Use the endpoint window $Y=\lfloor a^{2/59}(\log a)^3\rfloor$, with $Z=\lfloor Y/3^{50}\rfloor$. The valuation bounds and weighted allocation still apply. Both $h_j=O(a)$ satisfy $h_j^2\le Z^{59}$ eventually, since $Z^{59}/a^2$ tends to infinity.

For $M,Z>0$, put $r=\Omega(M)$ and $t=D_Z(M)$. When $t\le r$, let $A$ be the product of its $t$ smallest prime factors with multiplicity. The partial products from 1 through $A$ would give $t+1$ divisors at most $Z$ if $A\le Z$. Therefore $A>Z$. Every remaining prime factor is at least every one of the first $t$, so $A^r\le M^t$. It follows that $M^2\le Z^{59}$ implies $2r<59t$. When $r<t$ the same inequality follows directly.

Thus $2\Omega(h_1)+2\Omega(h_2)\le59T-2$. The weighted allocation gives $e_1+e_2\le55-2T$ and $T\le26$. Adding these estimates gives

$$
2\bigl(\Omega(m)+\Omega(n')\bigr)\le55T+108\le1538.
$$

Equality forces $T=26$ and $e_1+e_2=3$. The cofactor whose index has 3-adic valuation two has $t=1$, by the weighted allocation. The other has $t=25$. The strict factor-count estimates force the two 3-free cofactors to have 29 and 737 prime factors respectively.

Write $H$ for the 737-factor cofactor. Every prime factor $q$ of $H$ is at most $Z$. Otherwise $(H/q)^2\le Z^{57}$, $D_Z(H/q)\le25$, and the same geometric-mean argument gives $2\cdot736<57\cdot25$, a contradiction. Let $B$ be the product of the first 24 factors of $H$ in increasing order. Then $B^{737}\le H^{24}\le Z^{708}$, so $B\le Z$. Its 25 successive partial products include 1 and the first prime and exhaust all divisors of $H$ through $Z$. Every prime dividing $H$ lies among them, and all partial products after the first prime are composite. Hence $H=\ell^{737}$ for a prime $\ell$.

Consequently, if the bound 769 is attained, the two indices are $3\ell^{737}$ and $9h$ in some order, where $\Omega(h)=29$ and $h$ has no prime factor at most $Z$. In particular $i=3\ell^{737}+2$ or $i=3\ell^{737}-4$. For $i\le X$ this gives at most $2\lfloor((X+4)/3)^{1/737}\rfloor$ possible indices attaining 769. This equality profile is incompatible with the full branch, since its factor 9 brings in the excluded prime 17 via $F_9=34$. The implications below concern the weaker packing hypotheses in isolation. [Branch exclusion](FibonacciResidueRecipients.md#consequence-for-a-single-large-exterior-prime)

The equality case also prescribes a common modulus for 50 different repeated primes of $N$. Since $D_Z(\ell^{737})=25$, the powers $1,\ell,\ldots,\ell^{24}$ lie below or at $Z$. Taking these powers and their triples as divisors of $3\ell^{737}$ gives 50 distinct ranks, each divisible by $\ell^{713}$. Every one of their repeated recipients $b$ therefore satisfies $b\equiv\pm1\pmod{\ell^{713}}$. The divisors $1,3,9$ of $9h$ require three further distinct recipients. This fills all 53 unreserved places. The 50 recipients have size at least $\ell^{713}-1$, and the other three have size at least $h-1$. As $a$ grows, $\ell\asymp a^{1/737}$ and $h\asymp a$. Hence the index prime $\ell$ is smaller than every recipient, larger than the two bounded donors, and smaller than either original square-row base. It can occur in $N$ at most to the first power.

In particular every recipient with $b\equiv-1\pmod{\ell^{713}}$ must have even exponent $e$ in $N$. For odd $e$, the divisibilities $\ell^{713}\mid b+1\mid b^e+1\mid2N$ would give $\ell^2\mid N$, since $\ell$ is odd. The Lean module verifies this last row implication for every modulus $\ell^k$ with $k\ge2$.

### All 53 recipients have high Fibonacci valuations

Write $S$ for the 53 recipients. The next rank $j=3\ell^{712}$ divides $3\ell^{737}$ and differs from every assigned rank. The ranks on the other side divide an index with gcd 3 with $3\ell^{737}$. Neither original square-row base divides either cofactor, and a bounded donor cannot be primitive at such a large rank. Thus every primitive divisor of $H_j$ is simple. Stewart’s imprimitive bound and $\varphi(j)=2(\ell-1)\ell^{711}$ give
$$
W+O(\log a)\ge\log|H_j|\gg a^{712/737}.
$$

If some $b\in S$ exceeded $2^L+1$, its exponent would be zero at every terminal. The forest argument would give $W=O(L^{56})$, contradicting the last display because $56/59<712/737$. Hence every $b\in S$ is at most $2^L+1$, and its number of available exponents is $O(L/\log b)$. The other three terminal coordinates come from 2 and the two bounded donors. Counting roots and multiplying by their maximal log weight now gives
$$
W\ll \frac{L^{57}}{\prod_{b\in S}\log b},
\qquad
\prod_{b\in S}\log b\ll a^{1/43483}.
$$
Here $57/59-712/737=1/43483$. All 53 recipients have $\log b\gg\log a$, so each satisfies $\log b\ll a^{1/43483}/(\log a)^{52}$.

Fix any assigned rank $z$, with repeated recipient $b$. Every repeated primitive divisor of $H_z$ must equal $b$, since all unreserved bases have already been assigned distinct ranks. The imprimitive part has log weight at most $\log z$. The indices on the prime-power side have $\varphi(z)\gg z$ directly. On the other side the ranks are $h,3h,9h$ with $\Omega(h)=29$, so the same estimate follows from $\varphi(z)/z\ge 2^{-31}$. Every rank is at least a constant times $a^{713/737}$, and $713/737>57/59$. Consequently the simple contribution $W=O(a^{57/59})$ is $o(z)$, uniformly over all ranks. Stewart’s cyclotomic size bound then gives
$$
v_b(F_z)\log b\ \ge\ v_b(H_z)\log b\gg z,
\qquad
v_b(F_z)\gg \frac{z(\log a)^{52}}{a^{1/43483}}.
$$
The five ranks $\ell^{737},3\ell^{737},h,3h,9h$ are comparable to $a$. Their valuations are at least a constant times $a^{43482/43483}(\log a)^{52}$.

Each $z$ is the Fibonacci rank of apparition of $b$. In particular $b^2\mid F_z$ for all sufficiently large extremal candidates. For $b>5$, $z$ divides $b-(5/b)$, where $(5/b)$ is the Legendre symbol. Indeed Frobenius fixes $\alpha/\beta$ when 5 is a square modulo $b$ and sends it to its inverse otherwise. The quotient $(b-(5/b))/z$ is coprime to $b$, so the valuation at the rank equals the valuation at $b-(5/b)$. Thus all 53 recipients are distinct Fibonacci–Wieferich (Wall–Sun–Sun) primes. Their sizes tend to infinity with $a$. An unbounded family attaining 769 would therefore require infinitely many such primes. [Lengyel, equation (2)](https://www.fq.math.ca/Scanned/33-3/lengyel.pdf#page=3) · [McIntosh and Roettger, definition on p. 2087](https://doi.org/10.1090/S0025-5718-07-01955-2)

## Four Wieferich primes forced by 54 factors

For every sufficiently large candidate in the stated reciprocal square-row branch, $\Omega(m)+\Omega(n')\ge54$ forces **four distinct repeated Fibonacci–Wieferich primes**. Each is an unreserved prime $b\le2^L+1$ with its own Fibonacci rank of apparition $z$, and these four ranks are distinct. Uniformly for the four primes,
$$
z\gg\sqrt a,\qquad b\ge z-1,\qquad v_b(F_z)\gg a^{57/118}.
$$
If the two 3-free parts alone contain at least 29 prime factors together, there are **two distinct** such primes, with distinct ranks $z\gg a^{3/29}$ and valuations $v_b(F_z)\gg a^{148/1711}$. Either condition along an unbounded family therefore requires infinitely many distinct Wall–Sun–Sun primes. If only finitely many such primes occur as repeated primitive recipients in a family, its sufficiently large candidates have at most 53 factors in the two indices and at most 28 in their 3-free parts.

Let $t$ count the unreserved repeated bases larger than $2^L+1$, so $0\le t\le53$. Neither the two square-row bases nor these $t$ bases can occur among the terminal coordinates. The forest count in (2) gives $W\ll L^{57-t}\ll a^{(57-t)/59}$ uniformly over their identities.

For a divisor cutoff $Y$, consider ranks $z=M/d$ with $M\in\{m,n'\}$ and $d\mid M$, $d\le Y$. Divisors on the same side give distinct ranks. Across the sides a common rank divides $\gcd(m,n')=3$, so all growing ranks under consideration are distinct. Write $D=D_Y(m)+D_Y(n')$. We choose $Y$ below so that $W=o(z)$ uniformly in these ranks. The unconditional 769 bound yields $\varphi(z)/z\ge2^{-769}$, as every prime factor of $z$ divides one of the indices and $\Omega(z)\le769$. Thus $\log|H_z|\gg z$. Its simple prime factors contribute at most $W$ and its imprimitive part contributes at most $\log z$. Each rank must have an unreserved repeated primitive recipient, since the original square-row bases divide neither cofactor and the bounded donors cannot be primitive at growing ranks. Every recipient is primitive at only one rank, giving $D\le53$ at this adaptive cutoff.

At most $t$ ranks can have a primitive recipient exceeding $2^L+1$. Each of the other ranks requires some repeated prime $b\le2^L+1$ satisfying $v_b(F_z)\log b\gg z$, because there are at most 53 such contributors. Hence $v_b(F_z)\gg z/L$, and the primes obtained at different ranks are distinct. These valuations eventually exceed one, so the first-rank criterion above makes every such $b$ a Wall–Sun–Sun prime.

Write $m=3^v h$, $n'=3^w k$. The unconditional bound at an earlier cutoff gives $1\le v,w\le50$ eventually. Put $Z=\lfloor Y/3^{50}\rfloor$, $d=D_Z(h)$ and $e=D_Z(k)$, with $Z\ge1$ at the growing cutoffs below. Then
$$
(v+1)d+(w+1)e\le D,\quad 2(d+e)\le D,\quad v+w+2(d+e)\le D+2.
$$
The last inequality follows from $(v-1)(d-1),(w-1)(e-1)\ge0$.

For the total count choose $B=\lfloor59/(t+2)\rfloor+1$ and $Y=\lfloor K a^{1/B}\rfloor$, with $K$ a fixed constant large enough that $h,k\le Z^B$. Since $B\ge2$ and $59<(t+2)B$, we have $z\gg\sqrt a$ and $W=o(z)$. The prime-factor block inequality gives $\Omega(h)\le Bd-1$ and $\Omega(k)\le Be-1$. Thus
$$
\Omega(m)+\Omega(n')\le D+(B-2)\lfloor D/2\rfloor.
$$
If $D\le t+3$, put $J=\min(53,t+3)$. For every integer $0\le t\le53$ we have $J+(B-2)\lfloor J/2\rfloor\le53$. This 54-entry integer inequality is checked directly in Lean by `four_prime_cutoff_table`, whose proof has no axioms. For example, at $t=0$ the upper expression is 31, at $t=17$ it is 40, and throughout $28\le t\le53$ it is just $J$. Therefore a total of at least 54 gives $D\ge t+4$. The four resulting ranks without large recipients give the first valuation bound.

For the 3-free count and $t\le2$, use the divisors 1 and 3 on both sides. Their four distinct ranks are comparable to $a$, and at least two of them lack a large recipient. For $3\le t\le53$ put $R=\lfloor\min(53,t+1)/2\rfloor$ and $Y=\lfloor K a^{R/29}\rfloor$ with $K$ large enough that $h^R,k^R\le Z^{29}$. We have $R\le26$, so $z\gg a^{3/29}$. Also $59R<29(t+2)$ since $2R\le t+1$ and $t<57$. This gives $W=o(z)$. If $D\le t+1$, then $d+e\le R$. The fractional bound gives $R(\Omega(h)+\Omega(k))<29(d+e)\le29R$. Thus 29 factors force $D\ge t+2$. At both missing ranks the valuation is at least a constant times $a^{3/29-1/59}=a^{148/1711}$.

The height constants for $m,n'$ are fixed, and the cutoff choices depend only on the 54 possible values of $t$. A single sufficiently large threshold for $a$ works for the whole family. The Lean declarations `four_missing_of_multiplicity` and `two_missing_of_three_free_multiplicity` prove the divisor-count conclusions from the explicit finite hypotheses. The construction of high-valuation prime witnesses from the missing ranks is the written cyclotomic argument.

## A stronger prime bound in a smaller window

Put $G=\log a/\log\log a$. For every $k\le\exp(G/4000)$ counted from either cofactor, its repeated recipient may be chosen above $a\exp(G/53)$. Indeed, for each of at most 57 repeated primes $b\le T=a\exp(G/53)$, Stewart’s Lemma 4.3 bounds its log contribution to $F_m$ or $F_{n^\prime}$ by

$$
 O\bigl(a\exp[-(1/51.9-1/53-o(1))G]\bigr).
$$

For the finitely many primes below the effective threshold in the lemma, lifting at a fixed prime gives $O(1+\log a)$ instead. For the others apply Lemma 4.3 to the unramified primes above b in ℚ(√5), using $m,n^\prime=O(a)$. The function $x\exp[-\log x/(51.9\log\log x)]$ is increasing for large x, and the extra log factors and evaluation at T contribute $\exp(o(G))$. The strict inequality $1/51.9-1/53>1/4000$ absorbs these losses and the factor log log a in the cyclotomic lower bound. Equation (2) gives the same comparison for the simple primes. Thus for every such j the repeated primes up through T, the simple primes, and the imprimitive factor together fail to account for $H_j$. [Stewart, Lemma 4.3](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s11511-013-0105-y.pdf#page=14)

## Scope of the Lean proof

The Lean module proves the exact gcd of the two Fibonacci cofactors, separation of primitive recipients, the 53-slot count from explicit recipient witnesses, the congruence for square rows, the prime-factor block and geometric-mean inequalities, and the 769 bound and prime-power equality classification from the stated finite hypotheses. The construction of the primitive witnesses, the asymptotic estimates, and the resulting Wall–Sun–Sun condition use the written argument above. [Lean source](Research/ReciprocalFibonacciPacking.lean)
