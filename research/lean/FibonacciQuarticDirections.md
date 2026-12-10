# A restriction on the quotient of the Fibonacci indices by their common part with the candidate

Let $n$ be a unitary-perfect candidate in the full distinct-donor branch of Erdős 1052. For a reciprocal-square pair $p=F_i<t=F_{i+2}$, put $h=(i-2)/3$, $k=(i+4)/3$ and $M=hk$. The indices $h,k$ are coprime and none of 2, 3 and 5 divides $M$. The two square-row cofactors are $F_{3h},F_{3k}$, neither of which is divisible by $p$ or $t$. [Branch assumptions and index identities](FibonacciResidueRecipients.md)

**The quotient $M/\gcd(M,n)$ has at most 55 prime factors outside the two residue classes $1,-1\pmod {40}$, counted with multiplicity.** At most 110 distinct primes outside these classes can have square dividing $M$. The same constants hold for the least common multiple of all reduced indices over every reciprocal-square pair in a single candidate. The size of the candidate and its number of exterior nonseeds are unrestricted. [Lean proof](Research/FibonacciQuarticDirections.lean)

In fact, for the set $L$ of primes $\ell\mid M$ outside these two classes, put $t_\ell=v_\ell(M)$ and $e_\ell=v_\ell(n)$. There are integers $0\le d_\ell\le t_\ell$ satisfying

$$
 \sum_{\ell\in L}d_\ell\le55,\qquad
 \frac{(t_\ell-d_\ell)(t_\ell-d_\ell+1)}2\le e_\ell\quad(\ell\in L).
$$

The two classes omitted here are the only two of the 16 reduced residue classes modulo 40 where both the earlier sign modulo 8 and the full Fibonacci character modulo 5 are trivial. [Earlier inert-prime inequality](FibonacciInertPayments.md)

## The four possible Fibonacci residues

For odd $d$ coprime to 5, the Fibonacci recurrence modulo 5 gives

$$
 F_d\equiv \psi(d)=(-1)^{(d-1)/2}d\pmod5.
$$

This follows by checking the odd indices in one period of length 20. The sign is the character modulo four, so $\psi$ is multiplicative on odd integers coprime to 5. For each prime $\ell>5$ and level $j\ge1$, the integer $C=F_{\ell^j}/F_{\ell^{j-1}}$ therefore has residue $\psi(\ell)$ modulo 5. Every prime factor of $C$ has exact Fibonacci rank $\ell^j$. [Direct prime-power arithmetic](Research/FibonacciPrimePowerLayers.lean)

If $\ell\equiv9,11\pmod{20}$, then $\psi(\ell)=-1$. As $C\equiv4\pmod5$, it has a prime factor $q$ that is 2, 3 or 4 modulo 5. The rank is too large for $q=2$ or $5$. If $q\equiv2,3\pmod5$, Frobenius and strong divisibility give $\ell^j\mid q+1$. If $q\equiv4\pmod5$ and $\ell^j\mid M$, the prime $q$ divides $F_h$ or $F_k$ and hence one of $p^2+1,t^2+1$. In particular $q\equiv1\pmod4$, so $q\ne19$. The unique factor 5 in the unitary-perfect identity is already supplied by $19+1$. An odd exponent of $q$ would supply another factor through $q+1$. Consequently $q$ has even exponent. [Frobenius argument and earlier count](FibonacciInertPayments.md#which-layers-supply-their-index-prime)

For $\ell\equiv2,3\pmod5$, the earlier quadratic character gives a recipient $q$ with $\ell^j\mid q+1$. For $\ell\equiv3,5\pmod8$, the character modulo three gives a recipient $q\equiv2\pmod3$. Its exponent is even because $5+1$ already pays the simple prime 3, and $5$ cannot divide these square rows. These cases, together with $\ell\equiv9,11\pmod {20}$, cover all reduced residue classes modulo 40 except $1,39$. [Modulo-three proof](FibonacciResidueRecipients.md#counting-the-repeated-recipients) · [Quartic and combined proofs](Research/FibonacciQuarticDirections.lean)

## Counting all of the directions together

Choose one recipient for every $\ell^j\mid M$ with $\ell\in L$. Selected primes from distinct directions are different because their exact Fibonacci ranks differ. If a selected recipient $q$ has odd exponent $e_q$, then $\ell^j\mid q+1\mid q^{e_q}+1$. For each fixed $\ell$, multiplying its contributions and using $\prod_{b\mid n,\ b\ {\rm prime}}(b^{v_b(n)}+1)=2n$ bounds the sum of the levels $j$ paid this way by $e_\ell$. For $s$ distinct positive levels the sum is at least $s(s+1)/2$.

Let $d_\ell$ count the remaining levels. Their recipients have positive even exponent. The branch allows at most 57 repeated odd bases and the two paired primes do not divide either cofactor. Thus the sum of $d_\ell$ over all 14 residue classes is at most 55. [Exact-rank and valuation count](Research/FibonacciInertPayments.lean)

Since $s\le s(s+1)/2$, the exponent of $\ell$ in $M/\gcd(M,n)$ is at most $d_\ell$. This proves the quotient bound. A prime whose square divides $M$ must either divide this quotient or occur at least twice in $n$. All such index primes are at most $k<i\le F_i$. Removing $p,t$ from the branch cap leaves at most 55 repeated index bases. Together with the at most 55 distinct active primes in the quotient, this proves the bound of 110. [Quotient and squared-divisor theorem](Research/FibonacciQuarticDirections.lean)

Two explicit consequences give bounds even for index primes occurring only once. The three progressions $11,23,47\pmod {60}$ jointly contain at most 55 distinct prime divisors of $M$. Any present index prime in these classes is 2 modulo 3, hence repeated, and is 3 modulo 4. Every selected recipient is 1 modulo 4, so present index primes and the recipients of absent ones use disjoint places among the 55. The single progression $9\pmod {20}$ contains at most 110 distinct prime divisors of $M$. Every prime in this progression is at least 29 and is 4 modulo 5. Hence they must have even exponent since 19 already pays 5. There are at most 55 present bases and at most 55 absent ones. In both arguments each absent index prime can be counted with its full multiplicity. This covers, for instance, primes $71\pmod{120}$ and $9\pmod{40}$ that both earlier characters missed. [Residue-class caps](Research/FibonacciQuarticDirections.lean)

## One bound for all reciprocal-square pairs

The same bounds hold when $M$ is the **least common multiple of all the reduced indices $h,k$ from all reciprocal-square pairs in the same candidate**. In particular, after cancelling $\gcd(M,n)$, at most 55 prime factors with multiplicity remain outside $1,-1\pmod {40}$ across the whole family. The triangular inequality also holds with $t_\ell=v_\ell(M)$, the largest valuation across the family. Using an lcm counts a common prime-power level once.

Every level $\ell^j\mid M$ divides at least one reduced index $u$, since the $\ell$-valuation of an lcm is the maximum of its individual valuations. A prime of Fibonacci rank $\ell^j$ then divides $F_u$, so it belongs to a square row in the candidate. Choose one recipient per level across the entire family. The same valuation and even-exponent arguments apply to every chosen prime.

For a nonempty family take the largest first prime index $I$ among its pairs. All reduced indices $u$ are at most $(I+4)/3<I$. The primes $F_I,F_{I+2}$ have exact ranks $I,I+2$, since the Fibonacci numbers at all earlier positive indices are smaller. Thus neither divides any $F_u$. They also exceed all the primes dividing the lcm, since any such prime divides an individual $u$. These two bases can therefore be removed from the 57 repeated slots in both counts. The empty family gives $M=1$. [Finite-family lcm theorem](Research/FibonacciFamilyQuotient.lean)

## Examples in both exceptional classes

The first Fibonacci layer at $\ell=359\equiv-1\pmod{40}$ demonstrates a limit of this argument. Its only prime factor is $q=F_{359}$ itself. This prime is 1 modulo 3 and 1 modulo 5, and $359\nmid q+1$. The supplied Lean certificate checks the Fibonacci value, primality by the factored $q-1$ criterion, and all three residue conditions. At the other exceptional residue, $601\equiv1\pmod{40}$, the number $F_{601}$ is the product of exactly two primes. Each is 1 modulo 3, 5 and 601. Lean checks the full factorization, both primality certificates and all three residues. Thus this recipient property fails for individual layers in both omitted classes. A different simple prime does detect both examples. The prime $F_{359}$ and the smaller prime factor of $F_{601}$ both exceed 223 and are 6 modulo 7. Since $223+1$ already pays the candidate’s simple prime 7, either of these recipients, if present, must have even exponent. The examples identify the limit of the two tested small rows while leaving other rows available. [Exact certificate](Research/FibonacciExceptionalIndex.lean)

Lean derives both residue restrictions from the unitary product, the simple exponents at 3, 5 and 19, the odd indices coprime to 5, and membership of the Fibonacci row primes in the candidate. Its quotient theorem also takes the available repeated-prime set and its cap from the branch. [Combined quotient theorem](Research/FibonacciQuarticDirections.lean) Growing exponents at present index bases and arbitrarily many factors in the exceptional classes remain possible under these estimates. They leave the absolute bound on $v_2(n)$ open. [Classical background on Lucas sequences](https://doi.org/10.2307/1967797)

With $m$ reciprocal-square pairs, the contribution above the first level from primes in these classes that are absent or simple in $n$ is at most $55-2m$. Also $m\le27$. [Pair count and higher ranks](FibonacciPairMultiplicity.md)
