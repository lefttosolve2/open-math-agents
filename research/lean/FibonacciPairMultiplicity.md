# How reciprocal-square pairs limit higher Fibonacci ranks

In the full distinct-donor branch of Erdős 1052, let $n$ satisfy the unitary-perfect identity and take any family of $m$ distinct pairs of odd primes $p<t$ with $p^2\parallel n$, $t^2\parallel n$, $p\mid t^2+1$ and $t\mid p^2+1$. The branch has at most 57 repeated odd prime bases. Among them are two distinct donors $x,y$ between 41,249 and 63,472, each congruent to 1 modulo 3, with $2x-1$ and $2y-1$ prime. The branch also prescribes exponent one at 3, 5 and 19 and excludes 17. [Branch hypotheses](https://github.com/lefttosolve2/open-math-agents/blob/ed58dd7dc6865f8c4a094d2b9929d4f5897c4cf8/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H3.R1.H2.R1.lean#L96-L114)

Write $p=F_i$ and $t=F_{i+2}$. The reciprocal-square descent and the exclusions at 5 and 17 give $i\equiv89\pmod{90}$ and prime indices $i,i+2$. Form $M$ as the least common multiple of the reduced indices $(i-2)/3,(i+4)/3$ from the family. They are odd and coprime to 15. Write $e_\ell=v_\ell(n)$ and $t_\ell=v_\ell(M)$. Let $L$ contain the prime divisors of $M$ outside $1,-1\pmod{40}$. [Descent, cofactor identities and index congruence](FibonacciResidueRecipients.md) · [Prime-power layers and family lcm](FibonacciQuarticDirections.md)

**There are at most 27 reciprocal-square pairs. Across the whole family, the factors of $M$ in $L$ that occur at most once in $n$ satisfy**

$$
\sum_{\substack{\ell\in L\\ e_\ell\le1}} (t_\ell-1) + 2m \le 55.
$$

For two pairs this permits at most 51 occurrences beyond the first, summed across those primes. With 27 pairs it permits at most one. At that endpoint, at most two distinct primes in $L$ other than $x,y$ and outside $29\pmod{40}$ can have their squares dividing $M$. Including the two donors raises this last bound to four. These are necessary conditions and do not assert that a candidate with 27 pairs exists. [Lean proof of both inequalities](Research/FibonacciPairMultiplicity.lean)

## At 27 pairs, distinct residual rows have gcd two

Suppose the full distinct-donor candidate has 27 reciprocal-square pairs and satisfies the binary-row hypothesis of H1. In the Lean statement this last condition is a multiple $a$ of 16 and a repeated odd prime $z$ congruent to 2 modulo 3 dividing $2^a+1$. The original application takes $a=v_2(n)$. For the 54 square rows, let $u=(i-2)/3$ at base $F_i$ and $u=(i+4)/3$ at base $F_{i+2}$. **The reduced indices of distinct rows are pairwise coprime.** Their full residual Fibonacci cofactors therefore satisfy $\gcd(F_{3u},F_{3v})=F_3=2$. Every fixed odd prime outside the 54 paired bases divides at most one of the 54 complete square-plus-one rows. This leaves open the valuation contributed by that one row and contributions from other bases. [Coprimality, gcd and row-count theorems](Research/CoprimeFibonacciRows.lean)

If a prime $p$ divides two reduced indices, the index congruences give $p>5$. Odd prime divisors of exact Fibonacci ranks $p$ and $3p$ both exist. The two residual rows pay each of them, and none can be a paired base, since its partner would already supply a third contribution. Only the bounded donors $x,y$ and the binary-row prime $z$ remain. Thus at least one of the two ranks belongs to a bounded donor. Indeed, every odd prime dividing $F_{3p}$ must be one of $x,y,z$. [Shared-rank and support proofs](Research/SharedDonorDirections.lean)

For a bounded donor dividing $F_{3p}$ the square-row congruence gives residue 1 modulo 4. Combining this with the donor requirements leaves 116 values to check. For each value the certificate verifies a positive multiple of its Fibonacci rank. Checking the prime divisors of these multiples and testing divisibility of $F_{3p}$ leaves 23 candidate indices $p$. At every one, Lean checks an odd positive divisor of $F_{3p}$ that is coprime to the product of all 116 donors and differs from 1 modulo 64. Each of its prime factors would have to be $z$, but $z\equiv1\pmod{64}$. This exhausts the shared-prime cases. [Finite certificate](Research/SharedFibonacciDonorCertificate.lean) · [Donor sieve](Research/FibonacciDonorRanks.lean) · [Binary-row congruence](Research/FibonacciBinaryException.lean)

## At least 51 exterior nonseeds occur in the 54 residual cofactors

Under the same 27-pair and binary-row hypotheses, the 54 residual cofactors together contain at least **108 distinct prime divisors of $n$ greater than 5 and congruent to 1 modulo 4**. At least 53 occur with exponent exactly one in $n$. Since $2\mid n$ in the branch, at least 51 are exterior nonseeds: they lie outside the ten fixed simple primes and the two donor children and do not divide the binary row $2^{v_2(n)}+1$. Each belongs to a unique paired residual cofactor. [Lean proofs of the three counts](Research/ResidualPrimeCounts.lean)

For each reduced index $u$, take a prime $p\mid u$. The index congruences give $p>5$. Distinct odd prime divisors at exact Fibonacci ranks $p$ and $3p$ both divide $F_{3u}$. The gcd theorem prevents overlap between different rows, giving $2\cdot54=108$ distinct primes. If $t$ is the largest paired index, $F_t$ and $F_{t+2}$ are repeated bases outside this set: their prime ranks exceed every reduced index $u$ and are coprime to 3. At most 55 of the 108 primes can therefore lie among the 57 repeated odd bases. Of the resulting 53 simple primes, their size and residue exclude all ten fixed simple primes. Removing the two possible donor children leaves at least 51. A simple prime already supplied by a paired square row cannot also divide the binary row. [Construction of the rank witnesses](Research/SharedDonorDirections.lean) · [Definition of exterior nonseed](Research/ExteriorFibonacciRecipients.lean)

## Opposite exterior residues at the same level

Keep the 27-pair branch and take the index set to consist exactly of the actual reduced indices. Suppose an active prime $\ell>63472$ has $t=v_\ell(M)\ge4$. For **each** $2\le e\le t$ there are two distinct exterior nonseeds $p$ and $q$ satisfying

$$
  2\ell^e\mid p+1,\qquad 60\ell^e\mid q-1 .
$$

The first prime was supplied by the earlier upper-level theorem. For the second, the new elementary proof produces a prime of exact Fibonacci rank $3\ell^e$. At $m=\ell^e$, the quotients $F_{3m}/F_{3m/\ell}$ and $F_{3m}/F_m$ share a prime because $F_{3m}>F_{3m/\ell}F_m$. The Fibonacci quotient lifting lemma and the Frobenius congruences exclude the two maximal proper divisor indices. This proves primitive prime existence here for every prime $\ell>5$ and every $e\ge1$. [Kernel proof of existence and the exterior congruences](Research/OppositeExteriorLevels.lean)

A square row pays $q$. Its composite rank excludes all paired repeated bases, whose ranks are prime. The rank divides $q-1$ or $q+1$, so $q$ exceeds both bounded donors and the only remaining repeated base $\ell$. Thus $q$ is simple, and the binary row cannot also pay it. The simple rows at 5 and 19 already supply the unique factors of 3 and 5 in the candidate. Therefore neither 3 nor 5 divides $q+1$. The factor 3 in the rank rules out the inert Frobenius direction, and the split residue must consequently be $1$ modulo 5. The odd rank supplies the factor 4 in $q-1$. Together these give $60\ell^e\mid q-1$. In particular, the two exterior primes have different roles: $p+1$ contributes to the valuation at $\ell$, while $q+1$ is coprime to $\ell$. [Original unitary balance and saturation hypotheses](Research/FibonacciSelfPayments.lean)

If at most one exterior nonseed exceeds $B$, then $2\ell^t\le B+1$. At $B=2^{\lfloor a^{1/59}\rfloor}$ the previously certified $\ell\ge155{,}189{,}249$ yields **$a\ge110^{59}$ regardless of the negative index support**. These statements constrain a single candidate. The existence of candidates with 27 pairs and the full uniform exponent bound remain open. [Checked cutoff and exponent](Research/OppositeExteriorLevels.lean)

There is also a written size-free count for the 54 reduced indices $u$. Set $T=\sum_u(\tau(u)-1)$, where $\tau$ counts positive divisors. For every $d>1$ dividing one of the $u$, the ranks $d$ and $3d$ each have a primitive Fibonacci prime by the earlier odd-index primitive-divisor argument. These $2T$ ranks are distinct because different $u$ are coprime and all are coprime to 3. Their primes exceed 5, are 1 modulo 4, and divide the corresponding paired residual cofactors. The two largest paired bases miss every residual cofactor, leaving at most 55 repeated primes among these $2T$ primes. Removing the two possible donor children leaves at least $2T-57$ exterior nonseeds. In particular $\ell^t\mid M$ gives at least $51+2(t-1)$ exterior nonseeds if $t\ge1$. This all-divisor count combines the written general odd-rank theorem with the checked source and exclusion arguments. The two-sided congruence and cutoff above have independent complete Lean proofs. [Odd-rank theorem and its proof](SharedFibonacciRanks.md#exact-fibonacci-ranks) · [Counts and exclusions](Research/ResidualPrimeCounts.lean)

## A shared bound for every family size

Let $m$ be the number of reciprocal-square pairs in any selected family, and let $B\ge0$ be an arbitrary cutoff. Take a finite set $D$ of **distinct** powers $d=\ell^e$, with $\ell>5$ prime and $e\ge1$. Each must divide the reduced index of an actual row in the family and satisfy $60d\ge B$. Write $E_B$ for the exterior nonseeds greater than $B$. Then

$$
  |D|+2m\le55+|E_B|+|K|,\qquad
  K=\{q\in\{x,y,2x-1,2y-1\}:3d\le q+1\text{ for some }d\in D\}.
$$

In particular, if at most one exterior nonseed exceeds $B$, **$|D|+2m\le60$**. If every selected power is at least $42{,}315$, the bound is **$|D|+2m\le56$**. At $B=0$, take every prime power dividing the lcm $M$ of the actual reduced indices. This gives the size-free inequality $\Omega(M)+2m\le59+|E_0|$, where $\Omega$ counts prime factors with multiplicity. Each prime power occurs in at least one genuine reduced index, and every prime factor of these indices exceeds five. The result holds for any family size and any index prime $\ell>5$, including directions that the earlier active-prime test did not count. The hypotheses use the three saturated small exponents, the two bounded donors, the square rows, the unitary identity and the cap on repeated bases. [Complete Lean statements](Research/OppositeExteriorLevels.lean)

For each $d$ choose a prime $q$ of exact Fibonacci rank $3d$. Distinct ranks require distinct $q$, and $3d\le q+1$. The paired bases have prime ranks, so none can be $q$. If $q$ is repeated outside the two donors, it uses one of the at most $55-2m$ remaining repeated places. If $q$ is simple, then $60d\mid q-1$. It exceeds $B$ and is either an exterior nonseed or a donor child. Each donor or child used in this way belongs to $K$. The four listed numbers are at most $126{,}943$, which explains the second threshold. A direction shared by multiple rows is counted once.

For arbitrary composite divisors of the reduced indices the same injection applies whenever exact-rank primes exist. The written odd-index primitive-divisor theorem supplies them. The unconditional Lean family budget constructs its witnesses for all prime powers. A bounded number of high levels still permits arbitrarily many exterior primes below a cutoff that grows with the candidate, and the bound gives no cap on recurrence across candidates. [Written odd-index theorem](SharedFibonacciRanks.md#exact-fibonacci-ranks)

## At 27 pairs, only one large prime can reach a fourth power

**If there are 27 reciprocal-square pairs, at most one prime $\ell>63{,}472$ outside $1,-1\pmod{40}$ has $\ell^4\mid M$.** The exceptional prime can depend on the candidate. This bound includes $29\pmod{40}$.

More generally, for every family size $m$ and all the primes in $L$ together,

$$
\sum_{\ell\in L} \max\{t_\ell-\max(1,e_\ell),0\}+2m\le55.
$$

Indeed, a level $j>\max(1,e_\ell)$ cannot be supplied by an odd-exponent recipient. It would force $\ell^j\mid2n$ even though $v_\ell(2n)=e_\ell$. The even-exponent recipients for these levels are distinct and avoid both bounded donors and every paired base by the same rank argument. This single sum also controls the excess over the candidate valuation at primes that are repeated in $n$. [General excess bound](Research/FibonacciUpperLevels.lean)

To see the consequence at 27 pairs, fix the candidate, its two donors $x,y$ and the family. Delete the 54 paired bases and the two donors from the set of repeated odd prime bases, leaving a set $E$ of at most one prime. The primes in $E$ and the two donors are the only ones that might have exponent above two, since every paired base has exponent exactly two. Consequently

$$
\sum_{\ell\in L\setminus(E\cup\{x,y\})}\max(t_\ell-2,0)\le1.
$$

The omissions apply only to this last sum. The preceding excess bound includes every prime in $L$. Above $63{,}472$ the donors are absent automatically, so removal of $E$ alone leaves at most one occurrence beyond the second level. Any remaining prime whose fourth power divides $M$ would contribute at least two, which proves the headline. [Concentration and fourth-power count](Research/FibonacciPairMultiplicity.lean)

## What the exceptional fourth power forces in the candidate

Suppose the candidate has 27 reciprocal-square pairs. If a prime $\ell>63{,}472$ outside $\pm1\pmod{40}$ has $t=v_\ell(M)\ge4$, then

$$
v_\ell(n)\ \ge\ 2+3+\cdots+t\ =\ \frac{t(t+1)}2-1.
$$

In particular, $\ell^4\mid M$ forces $\ell^9\mid n$. If $\ell\equiv2\pmod3$ or $\ell\equiv4\pmod5$, its exponent in $n$ is even, so already $\ell^{10}\mid n$. In these cases an odd exponent would make $\ell+1$ pay a simple prime already supplied by $5+1$ or $19+1$. [Lean valuation and parity theorems](Research/FibonacciSelfPayments.lean)

The exceptional prime occupies the sole repeated slot outside the 54 paired bases and the two donors. Fix $2\le j\le t$. The paired bases have prime Fibonacci ranks, and the bounded-donor rank certificates exclude rank $\ell^j$. The exceptional prime itself cannot divide $F_{\ell^j}$. Thus every primitive prime of this upper layer occurs exactly once in $n$. The residue test then gives a simple prime $q_j$ of rank $\ell^j$ with $\ell^j\mid q_j+1$. Different ranks give distinct rows in the unitary product, so their contributions to $v_\ell(n)$ add. [Simple upper rows and their payments](Research/FibonacciSelfPayments.lean)

**No prime $\ell>5$ congruent to 3 or 5 modulo 8 can have $\ell^3\mid M$, at any size. At most one such prime can have $\ell^2\mid M$.** In these two classes every level requires an even-exponent recipient congruent to 2 modulo 3. Only a first level at an actual paired rank can use a paired base, and both donors are 1 modulo 3. Thus all occurrences beyond those first levels share the one remaining slot. Even including first levels, primes in these classes outside the actual paired ranks contribute at most one occurrence in total. In particular the only active residues modulo 40 for a fourth power are $7,9,17,23,31,33$. [Negative-class count](Research/FibonacciNegativeUpperLevels.lean) · [27-pair consequences](Research/FibonacciSelfPayments.lean)

For $\ell\equiv9$ or $31\pmod{40}$ the stronger bound is $v_\ell(n)\ge t(t+1)-2$. In particular, $\ell^{18}\mid n$ when $\ell^4\mid M$. Each upper Fibonacci quotient is 4 modulo 5. It divides a reduced Fibonacci row, and that entire row divides $2n$ by the reciprocal cofactor identities. Its primitive factors are simple in $n$, so the quotient is squarefree. The simple row at 19 precludes a factor congruent to 4 modulo 5. A squarefree product equal to 4 modulo 5 then has at least two distinct factors congruent to 2 or 3 modulo 5. Each gives a simple row paying the full $\ell^j$. [Two payments per level and cofactor bridge](Research/FibonacciDoublePayments.lean)

The test at 3 alone does permit a single payer. For example, $F_{49}/F_7=97\cdot6{,}168{,}709$. Both factors are prime and are 1 modulo 3. Only $97$ has $49\mid97+1$. The second prime is 4 modulo 5, where the additional row test applies. The existence of a candidate realizing any surviving exceptional prime and the uniform bound on $v_2(n)$ remain open. [Verified local example](Research/FibonacciLayerSeven.lean)

## Which index can use the remaining repeated prime?

Keep the 27-pair hypotheses and suppose a large exceptional prime $\ell$ exists. Let $q>5$ be a prime congruent to 3 or 5 modulo 8, and let $q^j\mid M$ with $j\ge1$. Call this occurrence unreserved if $j\ge2$ or if $q$ is outside the paired Fibonacci ranks $\{i,i+2:i\in I\}$. For an unreserved occurrence, $q^j$ is **the exact Fibonacci rank of $\ell$**, the least positive $r$ such that $\ell\mid F_r$. Its primitive recipient has even exponent, exceeds two, is 2 modulo 3 and belongs to a square row, so is 1 modulo 4. Once the pairs and donors are excluded, $\ell$ is the only available repeated recipient. Hence $\ell\equiv5\pmod{12}$ and $v_\ell(n)$ is even. For $\ell\equiv2,3\pmod5$ the rank also divides $\ell+1$. [Exact-rank identification](Research/FibonacciExceptionalCrossRank.lean)

In particular, if $\ell\not\equiv5\pmod{12}$, every prime $q>5$ congruent to 3 or 5 modulo 8 that divides $M$ occurs exactly once and is itself a paired rank. This condition applies even to the formerly possible single exception. [Squarefree paired-rank conclusion](Research/FibonacciExceptionalCrossRank.lean)

## The least negative index prime and the binary row

At 27 pairs, let $A$ be the primes $q>5$ dividing $M$ with $q\equiv3,5\pmod8$. Every $q\in A$ occurs **exactly once in $M$**. If $A$ is nonempty, its least member is the unique one outside the paired ranks. To see the descent, take a pair indexed by $i\not\equiv7\pmod8$. At least one of its actual reduced indices $(i-2)/3,(i+4)/3$ is $3$ or $5\pmod8$. That index is smaller than $i$ and has a prime factor in $A$. Thus any paired rank in $A$, whether $i$ or $i+2$, leads to a smaller member of $A$. The least member must be unreserved. Its first occurrence exhausts the one available unreserved occurrence, leaving only first occurrences at paired ranks. When $A$ is empty, all first indices are 359 modulo 360 and every paired base is 1 modulo 40. If the large fourth-power exception $\ell$ exists, this least prime is the exact Fibonacci rank of $\ell$. An exceptional prime outside $5\pmod{12}$ would force $A$ empty and every first pair index $i\equiv359\pmod{360}$. [Index descent and squarefreeness](Research/FibonacciIndexDescent.lean)

Write $a=v_2(n)$ and $S=\{p\text{ odd prime}:p^2\mid n\}$. Taking $N=S$ in the extension hypothesis of H1 gives a prime $z\in S$ with $z\mid2^a+1$ and $z\equiv2\pmod3$. Since $16\mid a$, the binary row forces $64\mid z-1$. Every Fibonacci number congruent to $1\pmod{16}$ is $1\pmod3$, and both bounded donors are $1\pmod3$. Hence $z$ occupies the sole repeated place outside the pairs and donors, even if $M$ has no large fourth-power exception. [Original H1](https://github.com/lefttosolve2/open-math-agents/blob/ed58dd7dc6865f8c4a094d2b9929d4f5897c4cf8/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H3.R1.H2.R1.lean#L96-L114) · [Fibonacci residue test](Research/FibonacciSixteen.lean) · [Binary witness](Research/FibonacciBinaryException.lean)

If $\ell>63{,}472$ is active and $t=v_\ell(M)\ge4$, then $\ell=z$, $v_2(\ell-1)\ge v_2(a)+2$, and $\ell\equiv257,449,833\pmod{960}$. When $A$ is nonempty, write $q=\min A$. In the split class $449$, $64q\mid\ell-1$. In the inert classes $257$ and $833$, $6q\mid\ell+1$. In all three classes, $\ell$ is the only prime divisor of $2^a+1$ congruent to $2\pmod3$. Its valuation in that row is odd, while $e=v_\ell(n)$ is even. Consequently some odd prime $b\mid n$ with $b\ne\ell$ has $v_\ell(b^{v_b(n)}+1)$ odd. [Rank, congruences and row parity](Research/FibonacciBinaryException.lean)

The binary row contributes in addition to the distinct simple rows at levels $2,\ldots,t$, giving $e\ge t(t+1)/2$. In class $449$, the complete reduced Fibonacci rows divide $2n$ by the reciprocal cofactor identities. Each level then has two distinct recipients, and evenness of $e$ sharpens the bound to $e\ge t(t+1)$. In particular, $\ell^{20}\mid n$ in this class. The existence of an exceptional prime and the uniform upper bound on $v_2(n)$ remain open. [Full-row divisibility](Research/FibonacciDoublePayments.lean) · [Binary payments in the candidate](Research/FibonacciBinaryException.lean)

## A fourth-power index prime forces a multiple of 1048576

Suppose the candidate has 27 reciprocal-square pairs. Let $M$ be the lcm of their reduced indices, and suppose an active prime $\ell>63{,}472$ has $\ell^4\mid M$. Here active means $\ell\not\equiv1,-1\pmod{40}$. Write $a=v_2(n)$. Keep the H1 hypotheses that $a$ is positive and divisible by 16, the binary-row witness, and the reciprocal-product bound $\prod_{z\in S}(1+5/z)\le5001/5000$ on the repeated odd primes $S$. Then $s=v_2(a)$ satisfies **$s\ge20$, $2^{20}\mid a$, and $2^{22}\mid\ell-1$**. These restrictions hold whether or not a negative-class index prime occurs. [Combined theorem](Research/FermatLayerExclusion.lean) · [Original hypotheses](https://github.com/lefttosolve2/open-math-agents/blob/ed58dd7dc6865f8c4a094d2b9929d4f5897c4cf8/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H3.R1.H2.R1.lean#L96-L114)

The exceptional prime divides the Fermat number $2^{2^s}+1$, has $\operatorname{ord}_{\ell}(2)=2^{s+1}$, and does not divide $a$. Its valuation in the entire binary row $2^a+1$ is already attained in that Fermat number. Testing the layers $4\le s\le12$ against the residue restrictions and the reciprocal budget leaves just the three possibilities below. Here $F_j$ denotes the ordinary Fibonacci number. [Fermat factors, order and valuation](Research/FermatBinaryRestrictions.lean)

| $s$ | $\ell$ | Contradiction in the candidate |
|---|---:|---|
| 7 | 59649589127497217 | A second simple row with base 59 supplies 3, whose only required copy is already supplied by the row with base 5. |
| 8 | 1238926361552897 | A second simple row with base 6813678835133 also supplies 3. |
| 10 | 45592577 | The simple row with base 6487031809 supplies 5, whose only required copy is already supplied by the row with base 19. |

For each line, divisibility of the Fermat number forces a companion prime into the candidate. The prime lies outside the donor interval, strictly between consecutive Fibonacci numbers, and differs from $\ell$. Thus if it were repeated it would occupy a second unreserved place. Its exponent must be one, so the next row is its successor. Iterating gives the indicated collision at 3 or 5. [Checked simple-row chains and prime certificates](Research/FermatBinarySimpleChains.lean)

There is also a check using only the least negative-class index prime when such a prime exists. All three candidate values of $\ell$ are 257 modulo 960. The preceding rank theorem gives $6q\mid\ell+1$ and $\ell\mid F_q$ for the least such prime $q$. That forces $\ell\mid F_{(\ell+1)/3}$, whereas modular fast doubling gives a nonzero residue in each case. The Fibonacci calculation covers the three tabulated exceptions. [Modular Fibonacci computation](Research/FermatFibonacciRank.lean) · [Rank argument for a nonempty support](Research/FermatLayerExclusion.lean)

For $s=13,18,19$, the Fermat number has two coprime divisors that are both 2 modulo 3. Each must contain a prime factor 2 modulo 3, contradicting uniqueness of $\ell$. At $s=14,15,16,17$, a certified divisor instead starts a chain of simple rows that reaches an already occupied row at 3 or 5. This leaves every candidate with $s\ge20$. Whether any such candidate exists, and whether $v_2(n)$ admits an absolute upper bound, remain open. [Certificates for layers 13 through 19](Research/FermatBinarySimpleChains.lean)

## Empty negative-index support and the paired square rows

Keep the 27-pair hypotheses above and a prime $\ell>63{,}472$ outside $\pm1\pmod{40}$ with $t=v_\ell(M)\ge4$. Suppose no prime $q>5$ dividing $M$ is 3 or 5 modulo 8. The paired indices are the actual reduced indices $(i-2)/3$ and $(i+4)/3$. Keep the positive binary exponent $a=v_2(n)$ divisible by 16 and the H1 binary-row witness. These hypotheses force the only prime divisors of $2n$ that are 2 modulo 3 to be among $2,5,\ell$. For every $d\mid2n$ coprime to 15 this gives $d\equiv(-1)^{v_2(d)+v_\ell(d)}\pmod3$. [Prime support and divisor character](Research/EmptyDonorParity.lean)

The binary row has odd $\ell$-valuation and the candidate has even $\ell$-valuation. At least one other prime row must therefore contribute an odd amount. Every such odd-base row has a simple prime base $b\equiv3\pmod4$, with $4\ell\mid b+1$, $v_2(b+1)$ even and $v_\ell(b+1)$ odd. Its base lies outside the binary row and every reduced Fibonacci number. In particular all the Fibonacci recipients at levels $j=2,\dots,t$ contribute even valuations, so the lower contribution $j$ rounds up to $2\lceil j/2\rceil$. Together with the binary row and the distinct exterior row, this gives $\ell^{12}\mid n$. For $\ell\equiv449\pmod{960}$ the two recipients per level strengthen this to $\ell^{22}\mid n$ when each reduced Fibonacci number divides $2n$. Catalan’s identities supply this divisibility for the actual pair indices. [Existence and location of the exterior row](Research/EmptyDonorParity.lean) · [Exact valuation bounds for all levels](Research/EmptyDonorRounding.lean)

There is a separate obstruction on **every one of the 54 paired square rows**. If $\ell$ divides $F_i^2+1$ or $F_{i+2}^2+1$ for any such pair, then $\ell$ must be a Fibonacci–Wieferich (Wall–Sun–Sun) prime. Explicitly, $\ell^2\mid F_{\ell-(5/\ell)}$, with the Legendre symbol $(5/\ell)$. In the first case $\ell\nmid i-2$, and in the second $\ell\nmid i+4$. Thus failure of the Wall–Sun–Sun congruence rules out all paired rows as sources of $\ell$ simultaneously. [Full paired-row theorem](Research/EmptyPairedSquareRows.lean) · [McIntosh and Roettger’s definition, p. 2087](https://doi.org/10.1090/S0025-5718-07-01955-2)

Catalan’s identity gives $F_i^2+1=F_{i-2}F_{i+2}$ and $F_{i+2}^2+1=F_iF_{i+4}$. The paired primes themselves differ from $\ell$. If the remaining cofactor is $F_{3u}$, every divisor $h$ of $3u$ has $v_\ell(F_h)$ even. For divisors of $u$ this follows from their residue classes $\pm1\pmod8$ and the prime support above. For $h=3d$ with $d\mid u$, the congruence $F_{3d}\equiv2\pmod{48}$ supplies the factor of 2 required by the same character. Comparing with $F_{\ell-(5/\ell)}$ gives the square divisibility. Finally, if $\ell$ also divided the cofactor index, passing from its gcd with $\ell-(5/\ell)$ to $\ell$ times that gcd would increase the valuation by exactly one, contradicting evenness at both divisors. [Composite-modulus lifting](Research/EmptyIndexFibonacci.lean) · [Full square-cofactor calculation](Research/EmptyPairedSquareRows.lean)

## Distinct exterior nonseeds at successive levels

Now take $J$ to consist exactly of the actual reduced indices. An exterior nonseed is a simple odd prime divisor of $n$ outside the ten fixed simple primes and the donor children $2x-1$, $2y-1$ that does not divide $2^a+1$. For every $2\le j\le t$ there is a different exterior nonseed $p_j$ with $2\ell^j\mid p_j+1$. With empty negative-index support the exponent can be rounded up to $2\lceil j/2\rceil$. The selected primes have distinct Fibonacci ranks of apparition, one for each level in that candidate. [Exterior family and distinctness](Research/ExteriorFibonacciRecipients.lean)

Suppose at most one exterior nonseed exceeds a cutoff $B$. Applying the two largest levels gives $2\ell^{t-1}\le B+1$ in general, and $2\ell^{2\lfloor t/2\rfloor}\le B+1$ with empty support. With the earlier reciprocal-product bound, the dyadic and residue restrictions give $\ell\ge155{,}189{,}249$. At the cutoff $B=2^{\lfloor a^{1/59}\rfloor}$ these imply **$a\ge83^{59}$**, strengthened to **$a\ge110^{59}$** when the negative support is empty. These bounds apply under the stated cutoff. The uniform upper bound and the possibility that exterior primes recur across different candidates remain open. [Threshold and exponent bounds](Research/ExteriorFibonacciRecipients.lean)

## Why each pair removes two possible recipients

The two rows in a pair give $(p^2+1)/t=F_{i-2}$ and $(t^2+1)/p=F_{i+4}$. Each prime dividing a Fibonacci number at either reduced index also divides the corresponding square row and hence $n$. Every odd such prime is 1 modulo 4, because $-1$ is a square modulo that prime. [Square-row identities](ReciprocalFibonacciPacking.md#weights-available-to-the-two-square-rows)

For each $\ell\in L$ and each level $2\le j\le t_\ell$, a reduced index is divisible by $\ell^j$. The earlier residue argument gives a prime recipient $q\mid n$ whose Fibonacci rank, the first positive $d$ for which $q\mid F_d$, equals $\ell^j$. If $v_q(n)$ is odd, that argument gives $\ell^j\mid q+1\mid q^{v_q(n)}+1$. By the unitary-perfect identity this forces $e_\ell\ge j$. Consequently, when $e_\ell\le1$, the recipient has even positive exponent. Distinct prime powers give different recipients because each prime has just one rank. [Choice of recipient](Research/FibonacciQuarticDirections.lean) · [Higher-level injection](Research/FibonacciUpperLevels.lean)

The $2m$ paired bases have the prime ranks $i$ and $i+2$. They are all distinct. The first indices in different pairs are distinct, and the two kinds of indices are 89 and 1 modulo 90 respectively. Strict increase of Fibonacci numbers in this range then separates their values. Every paired base exceeds $63{,}472$, since $F_{89}>63{,}472$. Thus the $2m$ paired bases and the two bounded donors already occupy $2m+2$ of the 57 places. In particular $m\le27$. No paired base has rank $\ell^j$ with $j\ge2$. [Pair cardinality and congruences](Research/FibonacciPairReservations.lean) · [Rank exclusion](Research/FibonacciUpperLevels.lean)

## The two bounded donors

For a bounded donor $q$ to be selected, it must divide a square row. This forces $q\equiv1\pmod4$ in addition to the donor condition $q\equiv1\pmod3$. Each possible $q$ therefore appears among $41{,}257+12a$ for $0\le a<1{,}852$. Sieving $q$ and $2q-1$ leaves 116 possibilities. None has Fibonacci rank equal to a prime power of exponent at least two. [Lean sieve and rank certificates](Research/FibonacciDonorRanks.lean)

For each survivor the certificate uses one of two exact checks. Either $q$ divides $F_r$ for a prime $r$, or there are coprime $d,e$ with $q\mid F_{de}$, $q\nmid F_d$ and $q\nmid F_e$. The first case forces the rank to divide a prime. In the second case any prime-power rank dividing $de$ would divide $d$ or $e$, contrary to the two nonzero residues. Lean verifies the sieve coverage and all 116 certificates with integer arithmetic. An independent computation iterating the Fibonacci recurrence to the first zero modulo each eligible prime gave the same list, with ranks between 350 and 30,859.

The selected higher-level recipients therefore lie outside all $2m+2$ reserved places, proving the first inequality. Prime ranks can coincide with *first* levels for other pairs. The subtraction of $2m$ counts only levels above the first.

## Squared index primes

The Fibonacci recurrence modulo 8 and modulo 5 gives $F_i,F_{i+2}\equiv1\pmod{40}$ or $F_i,F_{i+2}\equiv29\pmod{40}$ in every pair. If $\ell\in L$ is outside $29\pmod{40}$ and differs from $x,y$, a repeated $\ell$ in $n$ is therefore outside all $2m+2$ reserved places. There are at most $55-2m$ such repeated primes. Among the remaining $\ell$ with $e_\ell\le1$, each $\ell^2\mid M$ contributes at least one to the first inequality. This gives

$$
\#\{\ell\in L : \ell^2\mid M,\ \ell\not\equiv29\pmod{40},\ \ell\notin\{x,y\}\}+4m\le110.
$$

The bounds hold regardless of the number or sizes of exterior nonseeds. The Lean endpoint takes the explicit branch constraints, the prime Fibonacci indices and the square-row membership and congruence conditions as hypotheses. The argument above and the earlier descent supply them for the indicated reciprocal-square pairs. General cycles with other exponents and the absolute bound on $v_2(n)$ remain open. [Checked endpoints](Research/FibonacciPairMultiplicity.lean)
