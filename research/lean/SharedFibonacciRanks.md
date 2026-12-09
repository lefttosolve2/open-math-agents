# Rank layers in the full distinct-donor branch of Erdős 1052

Let $n$ be a unitary-perfect number, so $\prod_{p^e\parallel n}(p^e+1)=2n$. Write $a=v_2(n)$. In the full distinct-donor branch the set $S$ of repeated odd prime bases has at most 57 members, including two distinct bounded donors. Each simple odd prime divides exactly one numerator $x^{v_x(n)}+1$ and occurs there to exponent one. Let $O$ be the simple odd primes outside the bounded named list that do not divide $2^a+1$. Write $F_0=0,F_1=1$ for the Fibonacci sequence, $\tau$ for the divisor count, and $\Omega$ for the number of prime factors with multiplicity. All logarithms are natural.

## Shared indices of distinct reciprocal-square pairs

A reciprocal-square pair consists of two distinct odd prime bases $p<t$, both of exponent 2, with $p\mid t^2+1$ and $t\mid p^2+1$. Its reciprocal indices are $i,i+2$ with $p=F_i,t=F_{i+2}$. Its residual cofactors are

$$
 (p^2+1)/t=F_{i-2}=3p-t,\qquad (t^2+1)/p=F_{i+4}=3t-p.

$$

These formulas follow by descending $(x,y)\mapsto((x^2+1)/y,x)$ to $x=1$ and reversing the recurrence $w_{j+2}=3w_{j+1}-w_j$. Both $i,i+2$ are odd primes at least 5, since $F_b\mid F_c$ for $b\mid c$, and $F_3=2$. Thus $i\equiv5\pmod6$, both residual indices are odd multiples of 3, and neither residual cofactor of this pair is divisible by either paired prime. No two different pairs share a prime. Otherwise three consecutive odd indices $i,i+2,i+4$ would have odd prime Fibonacci numbers, although one index is divisible by 3. [Previous reciprocal-square argument and branch definitions](ReciprocalFibonacciPacking.md)

**Theorem 1.** Suppose the candidate contains $s\ge2$ such pairs. Select one residual index $N$ from one pair and one $M$ from a different pair. Then

$$
                 \tau(\gcd(N,M))\le59-2s\le55.                 \tag{1}

$$

In particular their gcd has at most five distinct prime factors and at most 54 prime factors counted with multiplicity. This holds at every size, with any number of exterior primes and arbitrary exponents on other repeated bases. If two starting indices differ by six, their middle residual index is shared and satisfies (1) itself.

Put $G=\gcd(N,M)$. For each $d\mid G$ with $d>3$, the rank calculation below supplies a prime $b_d$ whose least positive Fibonacci index is $d$. It is odd, since the rank of 2 is 3. Distinct $d$'s give different primes. Each $b_d$ divides $F_N$ and $F_M$ and therefore two distinct numerator rows. Unique supply forces $b_d\in S$. Moreover $b_d$ cannot be a base of *any* reciprocal-square pair. Its partner already contributes to its valuation. If that partner supplies either selected row, the residual cofactor of the row is coprime to $b_d$. If the partner supplies neither selected row, there would be at least three numerator valuations at a base of exponent two. Thus there are at most $|S|-2s$ eligible primes. Only the divisors 1 and 3 were omitted. This proves (1) and the factor bounds follow from $2^{\omega(G)}\le\tau(G)$ and $\Omega(G)+1\le\tau(G)$.

The same counting works simultaneously across every pair of residual rows from different reciprocal-square pairs. The union of their common divisor indices greater than 3 has at most $|S|-2s$ members. Choose one primitive prime for each index in the union and apply the same valuation argument to any row pair carrying that index. Different indices still give different primes.

## Large children of a repeated power

Put $L=\lfloor a^{1/59}\rfloor$, $Y=2^L$. Suppose at least $g\ge1$ members of $S$ exceed $Y$. Fix $\kappa>0$ and $0<\delta<g/59$. Let $x\in S$, $e=v_x(n)=2^v m$ with $m$ odd, and $Z=e\log x\ge\kappa a$. Define

$$
 H_x=\#\{h\mid m:h\le Z^\delta,\ 2e/h>2\}.

$$

**Theorem 2.** For all sufficiently large $a$, the row $x^e+1$ has at least $\max(0,H_x-|S|+1)$ distinct direct simple children above $Y$, all exterior, all $1\bmod 2^{v+1}$. More precisely each eligible $h$ supplies a distinct repeated or exterior prime at which the order of $x$ is exactly $2e/h$. The exterior counts from different source rows can be added because simple primes have unique suppliers. If $e$ is even, every such child supplies exactly one dyadic unit through its own successor. No hypothesis restricts how many large exterior primes exist.

For the mass estimate used here, collect all direct simple odd children $p\le Y$ of the odd repeated rows. From each follow one chain of simple children to a terminal $u$. The chains end because an odd prime divisor of $p+1$ is smaller than $p$. Two distinct starting children cannot merge by unique supply, and neither can be a descendant of the other because each has a repeated parent. Each terminal successor $u+1$ uses only 2 and the at most $57-g$ repeated primes through $Y$. There are $O((1+L)^{58-g})$ possible exponent vectors, since $u+1\le Y+1$. The total log weight $W$ of the collected direct children is therefore

$$
                       W\ll(1+L)^{59-g}\ll a^{1-g/59}.         \tag{2}

$$
A simple direct child enters its parent's numerator only once. This argument places no limit on the number or sizes of simple children above $Y$. [Preceding two-row terminal estimate](ReciprocalFibonacciPacking.md#weights-available-to-the-two-square-rows)

For each eligible $h$, set $j=2e/h$. The distinct cyclotomic factors $\Phi_j(x)$ divide $x^e+1$. Möbius inversion of $x^j-1$ gives

$$
                    \log\Phi_j(x)=\varphi(j)\log x+O(1)

$$
uniformly in $x\ge2$, because $\sum_{d\ge1}|\log(1-2^{-d})|<\infty$. If an odd prime $b\mid\Phi_j(x)$ has order $r<j$, odd-prime lifting at $x^r-1$ and Möbius inversion give $j/r=b^k$ for some $k\ge1$, with $v_b(\Phi_j(x))=1$. The 2-part is at most 2 for $j>2$: for odd $x$, $\Phi_j(x)\equiv\Phi_j(1)\pmod2$, and $\Phi_j(1)$ is 1 except at prime powers, where it is that prime. At $j=2^k>2$, $\Phi_j(x)=x^{2^{k-1}}+1\equiv2\pmod8$. Thus the entire contribution of primes of order different from $j$ divides $j$.

For any fixed $\eta>0$, $\varphi(j)/j\gg_\eta j^{-\eta}$, by multiplying $1-1/b\ge b^{-\eta}$ over sufficiently large prime divisors $b$ and absorbing finitely many small ones. Now $j\log x=2Z/h\ge2Z^{1-\delta}$ and $j\ll Z$. Take $\eta>0$ so small that $\delta+\eta<g/59$. The logarithm of the exact-order part is $\gg Z^{1-\delta-\eta}$ and exceeds (2) for large $a$. At least one prime of exact order $j$ is repeated or a simple child above $Y$. Such a simple child cannot be a binary seed, since it already has a different supplier, and the finitely many named primes are bounded. Distinct orders give distinct children, and $x$ is not its own child. This proves the theorem. Removing $j=2$ in the definition of $H_x$ is essential for odd $e$, since $x+1$ can have a large dyadic valuation.

The smallest $k$ prime factors of $m$, counted with multiplicity, have product at most $m^{k/\Omega(m)}$ for $m>1$. Indeed every factor in the prefix is at most every factor in the suffix. Multiplying those inequalities proves the assertion after raising to $\Omega(m)$. These products give distinct divisors. As $m\le Z$, when $e$ is even we have $H_x\ge1+\lfloor\delta\Omega(m)\rfloor$, and for odd $e$ removing $h=e$ costs at most one. Consequently unbounded odd exponent multiplicity in such a source forces unboundedly many large direct exterior children. [Previous formal divisor multiplicity estimates](Research/ReciprocalFibonacciPacking.lean)

## An exponential reciprocal-square cycle with arbitrary exterior primes

Suppose a reciprocal-square pair has $\log p\ge\kappa a$. Its two bases both exceed $Y$ for sufficiently large $a$. For $N_-=i-2,N_+=i+4$, Binet's formula gives $N_\pm\gg_\kappa a$, and $\gcd(N_-,N_+)=3$. Let $E$ count the distinct simple exterior primes above $Y$ dividing these two rows. They are all $1\bmod4$ because they divide an odd square plus one. Fix $2\le g\le57$ for which at least $g$ repeated bases exceed $Y$, and $0<\delta<g/59$.

**Theorem 3.** For sufficiently large $a$,

$$
           \sum_{N=N_-,N_+}\#\{h\mid N:h\le N^\delta\}\le 53+E.  \tag{3}

$$
In particular $E>\delta(\Omega(N_-)+\Omega(N_+))-53$. This counts the large children of the two specified rows, regardless of the number of large primes elsewhere.

For each eligible $h$ take $j=N/h\ge N^{1-\delta}$. The Fibonacci rank estimate below shows that the logarithm of the product with multiplicities of the prime factors of $F_j$ of rank exactly $j$ is $\varphi(j)\log((1+\sqrt5)/2)+O(1+\log j)$. It exceeds (2) since $N\gg a$ and $(1-\delta)(1-\eta)>1-g/59$ for a sufficiently small fixed $\eta>0$. Thus some prime of rank $j$ is repeated or belongs to $E$. Distinct $h$'s within either index give different ranks. The two rank sets are disjoint since $\gcd(N_-,N_+)=3$ and all these ranks grow. Neither paired prime divides either residual cofactor. The two bounded donors have uniformly bounded Fibonacci ranks and so cannot be selected. At most $57-2-2=53$ remaining repeated primes are available. The prefix inequality gives the stated bound on $E$.

When there is exactly one exterior prime above the cutoff, the earlier singleton argument rules it out as a recipient of either square row. The subsequent exclusion of 17 sharpens the total index multiplicity bound to 768. Inequality (3) applies with arbitrarily many exterior primes and counts only those supplied by the two chosen rows. [Earlier singleton bound](ReciprocalFibonacciPacking.md#the-endpoint-bound-and-its-equality-case) · [Full-branch refinement](FibonacciResidueRecipients.md#consequence-for-a-single-large-exterior-prime)

## Exact Fibonacci ranks

The primitive-divisor theorem for real Lucas sequences goes back to Carmichael. The following argument proves the odd Fibonacci case used here and bounds the logarithmic weight of primes of exact rank. [Carmichael, part I](https://doi.org/10.2307/1967797) · [Carmichael, part II](https://doi.org/10.2307/1967798) · [Stewart, On divisors of Lucas and Lehmer numbers](https://arxiv.org/abs/1008.1274)

Write $\alpha=(1+\sqrt5)/2$, $\beta=(1-\sqrt5)/2$, and $C_j=\prod_{d\mid j}F_d^{\mu(j/d)}$ for odd $j>1$. Binet's formula gives

$$
             |\log C_j-\varphi(j)\log\alpha|\le1 .

$$
Indeed the constant from $\sqrt5$ cancels. With $z=|\beta/\alpha|=\alpha^{-2}$, the absolute error is bounded by $\sum_{d\ge1}-\log(1-z^d)\le z/(1-z)^2=1$.

For a prime $b$, its rank $r$ is the least positive integer with $b\mid F_r$. For $A=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$, one has $A^j=F_jA+F_{j-1}I$. Thus $r$ is the order of $A$ modulo scalars over the finite field, and $b\mid F_j$ exactly when $r\mid j$. For odd $b$,

$$
                v_b(F_{rh})=v_b(F_r)+v_b(h).

$$
Expand $(F_{r-1}I+F_rA)^h$ and take its top-right entry. The linear term has the indicated valuation, as $F_{r-1}$ is coprime to $F_r$. All higher terms have strictly higher valuation by $v_b\binom hk\ge v_b(h)-v_b(k)$ and $(k-1)v_b(F_r)>v_b(k)$ for $k\ge2$ and odd $b$. For $b=2$ and odd $rh$, $h$ is odd and every higher term has at least twice the linear term's valuation.

Möbius inversion now gives nonnegative valuations for $C_j$. A rank-$j$ prime enters with its entire valuation in $F_j$. A prime of smaller rank $r$ enters precisely when $j/r$ is a positive power of that prime, with valuation one. Indeed the convolution of $v_b(h)$ with $\mu$ is the indicator of the positive powers of $b$. In particular $C_j$ is integral and its old-prime part divides $j$. This proves the rank estimate used in (3).

For odd $j\ge256$, $\varphi(j)\ge\sqrt j$, by checking each odd prime power. Then $\sqrt j\log\alpha-1>\log j$: it holds at 256 and the difference is increasing thereafter. Hence $C_j>j$, forcing a rank-$j$ prime. For odd $5\le j<256$, the finite Lean calculation finds a factor of $F_j$ larger than one and coprime to the product of $F_d$ over the proper positive divisors of $j$. Any prime divisor of this factor has rank $j$. This completes the proof of (1). [Finite rank calculation](Research/SharedFibonacciRanks.lean)

The estimates leave open the case of a single cycle with bounded odd-index multiplicities, or several cycles with little shared factorization. They also allow repeated exponents that are powers of two. They do not give a uniform bound on $a$.

The Lean module proves the existence of an odd prime of exact Fibonacci rank for all odd indices from 5 to 255. It also proves the shared-index count from higher-rank witnesses and the prime supply conditions, and it proves the valuation argument excluding every paired base. The proof of existence for larger indices and the asymptotic layer estimates are written above. The module reuses the earlier `PrimitiveAt` definition and its uniqueness theorem, together with Mathlib's Fibonacci gcd and divisibility theorems. [Lean source](Research/SharedFibonacciRanks.lean) · [Previous packing module](Research/ReciprocalFibonacciPacking.lean)
