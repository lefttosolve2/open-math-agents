# How a Fibonacci index charges the exponent of an index prime

Consider a reciprocal pair of repeated primes $p=F_i<t=F_{i+2}$ in the full distinct-donor branch of Erdős 1052. Write $i-2=3h$ and $i+4=3k$. The preceding index theorem gives $i\equiv89\pmod{90}$, $\gcd(h,k)=1$, and $k=h+2$. The two square-row cofactors are $F_{3h},F_{3k}$. Neither $p$ nor $t$ divides either cofactor. [Index theorem and branch assumptions](FibonacciResidueRecipients.md)

For a candidate $n$, write $v_\ell(n)$ for the exponent of $\ell$ in $n$, taking value zero when $\ell$ is absent. Let $L$ consist of the prime factors $\ell>5$ of $hk$ congruent to 2 or 3 modulo 5. Put $t_\ell=v_\ell(hk)$ and $e_\ell=v_\ell(n)$. There are integers $0\le d_\ell\le t_\ell$ such that

$$
 \sum_{\ell\in L}d_\ell\le55,\qquad
 \frac{(t_\ell-d_\ell)(t_\ell-d_\ell+1)}{2}\le e_\ell
 \quad(\ell\in L).
$$

Each $d_\ell$ counts levels whose chosen recipient has even exponent. For example, if $\ell$ is absent, all $t_\ell$ levels count against 55. If $\ell$ occurs once, at least $t_\ell-1$ levels count. All index primes in $L$ share the same 55 slots.

There is also an absolute bound for the two progressions $23,47\pmod {60}$. Let $B$ be the primes in these progressions dividing $hk$. Then

$$
 |B|\ \le\ \#\{\ell\in B:\ell\mid n\}
       +\sum_{\substack{\ell\in B\\\ell\nmid n}}v_\ell(hk)\ \le\ 55.
$$

This includes both progressions $23,47\pmod {120}$, which are 7 modulo 8. The previous modulo-3 character counted only index primes that are 3 or 5 modulo 8. Both bounds here allow arbitrary sizes and arbitrarily many exterior nonseeds. [Lean theorems](Research/FibonacciInertPayments.lean)

## Which layers supply their index prime?

Let $\chi$ be the quadratic character modulo 5. At odd $d$ coprime to 5, the Fibonacci recurrence gives $\chi(F_d)=\chi(d)$. Checking the 20 residues suffices because $(F_{20},F_{21})\equiv(0,1)\pmod 5$. Thus for $\ell\in L$ and $1\le j\le t_\ell$ the integer

$$
 C_{\ell,j}=F_{\ell^j}/F_{\ell^{j-1}}
$$

has character $-1$. Some prime divisor $q$ has $\chi(q)=-1$. Every prime factor of this layer has exact Fibonacci rank $\ell^j$, by coprimality of the quotient with the preceding Fibonacci number and strong divisibility. In particular $q$ is odd since the rank of 2 is 3. Distinct choices of $(\ell,j)$ have distinct ranks and therefore distinct selected primes. [Prime-power layer proof](Research/FibonacciPrimePowerLayers.lean)

Quadratic reciprocity gives $(5/q)=(q/5)=-1$. In the quadratic algebra over $\mathbb F_q$ take $w^2=w+1$ and $u=2w-1$. Then $u^2=5$ and Euler's criterion gives $u^q=-u$. Hence $w^q=1-w$ and $w^{q+1}=-1$. The coefficient of $w$ in $w^{q+1}$ is $F_{q+1}$, so $q\mid F_{q+1}$. Its exact rank divides $q+1$ by strong divisibility. This proves $\ell^j\mid q+1$ for the selected $q$. These classical Fibonacci facts have direct kernel proofs here. [Frobenius and layer arithmetic](Research/FibonacciPrimePowerLayers.lean) · [Exact-rank witnesses](Research/FibonacciInertPayments.lean) · [Carmichael on characteristic factors](https://doi.org/10.2307/1967797)

As $h,k$ are coprime, $\ell^j$ divides one of these two numbers. Thus $q$ divides $F_h$ or $F_k$, hence a square-row numerator, and is a prime factor of $n$. If $e_q=v_q(n)$ is odd, then $\ell^j\mid q+1\mid q^{e_q}+1$. The selected primes are distinct. Multiplying the corresponding divisors and using $\prod_{b\mid n,\ b\ {\rm prime}}(b^{v_b(n)}+1)=2n$ shows that the sum of the level numbers $j$ of these odd-exponent rows is at most $v_\ell(n)$. For $s$ distinct positive integers that sum is at least $s(s+1)/2$.

The remaining selected primes have positive even exponent and are repeated. The full branch has at most 57 repeated odd primes, and $p,t$ divide neither residual cofactor. Thus all even-exponent selections together consume at most 55 different primes. This proves the first bound. The two bounded donors may occur among the 55. [Branch hypotheses and reserved primes](FibonacciResidueRecipients.md#counting-the-repeated-recipients)

## Why the progressions share a cap

Every $\ell\in B$ is 2 modulo 3 and 3 modulo 4. If $\ell$ divides $n$, its exponent must be even. Indeed, $5+1$ already supplies the only factor 3 in the unitary-perfect identity, and an odd exponent at $\ell>5$ would supply a second one. Also $\ell\le k=(i+4)/3<i\le F_i$ for $i\ge89$, so $\ell$ differs from $p,t$. All such present index primes occupy distinct slots among the same 55 repeated primes.

Every selected recipient $q$ divides $p^2+1$ or $t^2+1$, hence $q\equiv1\pmod4$. Thus no selected recipient equals a present index prime in $B$. If $\ell\in B$ is absent, its $t_\ell$ distinct recipients must all have even exponent. Counting these recipients and the present index bases gives the second bound. The same proof leaves at most 55 minus the number of present bases in $B$ for the sum of deficits over the whole of $L$.

Dropping the condition modulo 4 gives a wider pair of progressions with a bound of 108. Let $B'$ be the prime factors of $hk$ congruent to 2 or 8 modulo 15. Every present member is repeated by the same modulo-3 argument. The two bounded donors are both 1 modulo 3 and $p,t$ are too large, so at most $57-4=53$ present members are possible. For the absent members the full sum of their multiplicities is at most 55 by the joint inequality. Consequently the sum of this multiplicity count and the number of present members is at most $108$. [Wider residue-class theorem](Research/FibonacciInertPayments.lean)

Lean checks the arithmetic character calculation, the exact-rank witness and successor divisibility, the joint valuation inequality from the unitary product, and the bounds of 55 and 108 from the explicit repeated-prime and square-row conditions. The preceding paragraphs derive those conditions for the stated branch. A present index prime can still have a growing exponent. Split primes congruent to 1 or 4 modulo 5 also lie outside this argument. An absolute bound on $v_2(n)$ in the full distinct-donor branch remains open. [Proof declarations and their hypotheses](Research/FibonacciInertPayments.lean)

The full quartic character extends the triangular bound to all index primes outside 1 and −1 modulo 40. After cancelling the candidate against the product of the two indices, at most 55 prime factors in those 14 classes remain, counted with multiplicity. [Combined quotient theorem](FibonacciQuarticDirections.md)
