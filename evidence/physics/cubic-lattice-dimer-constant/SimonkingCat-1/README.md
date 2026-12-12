# A helical upper bound for the simple cubic dimer constant

The quantity is the natural logarithm of the perfect matching count per **site** in the thermodynamic limit. The proposed enclosure is

$$ 0.4400758426 \le \ell_3 \le 0.451800. $$

The contribution is the upper endpoint. It is below the 0.452010 in [Huang et al., Appendix A.4](https://arxiv.org/pdf/2610.24944#page=20). The lower endpoint just evaluates Schrijver's theorem. Stronger lower bounds exist, including the one in [Lavi's preprint](https://hexagonmath.org/pdf/2611.00227v1), and [PR 232905](https://github.com/lefttosolve2/open-math-agents/pull/232905) reports a further improvement. No proof or numerical data from those claims are needed here. The exact value remains open.

## 1. A one-dimensional quotient that bounds the bulk from above

Write $P(G)$ for the number of perfect matchings. For a bipartite graph and a two-sheeted cover we have

$$ P(\widetilde G)\le P(G)^2. $$

Indeed, a matching projects to doubled edges and disjoint cycles. Each doubled edge has one possible lift. Once one lift of one edge on a cycle is selected, all other lifted edges of that cycle are forced, so there are at most two choices. An ordered pair of base matchings with this same multiset has exactly two choices on each cycle because the cycles are even. Sum over multisets.

For even $L>62$, project $\mathbb Z^3$ onto $\mathbb Z/L$ by

$$ (u,v,w)\mapsto 21u+29v+31w \pmod L . $$

The three integers have gcd one. The image graph $G_L$ has six distinct neighbors at displacements $\pm21,\pm29,\pm31$ and is bipartite by parity. Let $\Lambda$ be the period kernel. The quotients by $2^j\Lambda$ cover $G_L$ through $3j$ successive double covers, obtained by doubling basis vectors one at a time. All six directions lift uniquely. Their normalized log counts are bounded above by $\log P(G_L)/L$.

For clarity, the bulk inequality does not assume a thermodynamic limit for skew boxes. For $j\ge1$ the default matching from even first coordinates to the next odd first coordinate descends to the large quotient. In a half-open fundamental parallelepiped of $2^j\Lambda$, keep every aligned box $kz+[0,k)^3$ fully inside it, for fixed even $k$. These boxes are unions of default dimers and can each be tiled independently with any free-box matching. Only a boundary layer of thickness $O(k)$ is lost, a vanishing proportion for fixed $k$ as $j$ grows. Keep the default matching elsewhere. First send $j$ to infinity, then $k$ to infinity, using the free-box limit in the [problem](https://lefttosolve.com/physics/p/cubic-lattice-dimer-constant). Thus

$$ \ell_3\le L^{-1}\log P(G_L). $$

## 2. Occupancy transfer and a middle-sector lemma

Let $c=31$. Before processing site $t$, bit $x_j$ records whether site $t+j$ was already occupied by an edge from the past, for $0\le j<c$. Append an empty bit at $c$. If $x_0=1$, just drop it. Otherwise choose any empty position among $21,29,31$, mark it, then drop bit zero. Let $T$ count these transitions with rows indexed by the initial mask. An indexed cyclic walk reconstructs a unique matching, and a matching uniquely specifies its walk by recording the occupied positions at every cut. No occupancy survives longer than $c$ steps. Since $L>2c$, each undirected edge has one short positive direction, so $P(G_L)=\mathrm{tr}(T^L)$.

Encode a mask by $p_j=x_j\mathbin{\mathrm{xor}}(j\bmod2)$ and let $K=\sum_j p_j$. A single step takes $K$ to $c-K$. To see this, use absolute site parity in the encoding first. Consuming an occupied head or matching a free head at distance $c$ preserves the encoded bit of the recycled slot. Matching at the other distances swaps two opposite encoded bits. Returning to relative parity at the new cut complements every bit.

Here is why checking just **one** block of $T^{186}$ is sufficient. Write $A_k(L)$ for the sum of all entries of $T^L$ in rows of weight $k$. We prove

$$ A_k(L)A_{c-k}(L)\ \le\ A_{15}(L)A_{16}(L). $$

Represent an open walk by a matching covering all internal vertices $0,\ldots,L-1$. Include their allowed forward edges, retaining the $c$ exterior destinations on the right. At the left, an initial bit $x_j=1$ means that the edge from a distinct dummy vertex $j-c$ to $j$ is selected. No exterior vertex has to be covered. This counts each walk once, with the final mask unrestricted.

Superpose a red and a blue matching and fix their uncolored multiset. Double edges are forced. The other components are alternating cycles and paths with exterior endpoints. Each has two independent colorings. The sum of the two initial weights is fixed because

$$ K=15+\sum_{j=0}^{30}(-1)^j x_j. $$

Consider only multisets for which this sum is 31. A path with both endpoints on the left contributes zero to the red-minus-blue weight difference. Indeed, left leaves of the same parity force an even-length path, whose two end edges have opposite colors. For opposite parities the path has odd length and its end colors agree, while their signs in $K$ differ. A path with no left endpoint also contributes zero. Each of the $r$ left-to-right paths independently contributes $+1$ or $-1$. Hence the multiplicities as a function of the weight difference are proportional to binomial coefficients and largest at difference $\pm1$ ($r$ is odd). Summing proves the displayed inequality.

For even $L$, the traces of the blocks starting at $k$ and $c-k$ are equal by cyclically moving the first transfer past the other $L-1$ steps. Each trace is at most the corresponding entry sum. It follows that

$$ P(G_L)\le32\sqrt{A_{15}(L)A_{16}(L)}. $$

The weight-15 and weight-16 blocks of $T^2$ have the forms $AB$ and $BA$, so their nonzero spectra agree. If $B_{15}$ denotes the weight-15 block of $T^{186}$, use $L=186m$ and let $m$ grow. The $m$-th roots of the entry sums of the powers of each nonnegative block tend to its spectral radius by the finite-dimensional spectral radius formula. Consequently

$$ \ell_3\le \frac{\log \rho(B_{15})}{186}. $$

## 3. Evaluating one sweep without a matrix

Number the $c$ circular slots by their initial positions. Keep using the parity of the absolute site represented by each slot. In step $i=0,\ldots,30$ the recycled slot is $i$. The two alternatives to the baseline action use position $j=(i-g)\bmod c$ for $g=10,2$, corresponding to positive edge lengths $c-g=21,29$. A baseline action is always available and preserves the encoded word. An alternative requires two vacancies. Thus, with $u=i\bmod2$, a row with bits $(p_i,p_j)=(u,1-u)$ has one additional successor with those bits swapped. The transfer at that site is the product of two elementary shears, each adding the swapped entry into the indicated entry. Neither alternative can feed the other at the same site because both change the head bit in the same direction.

Let $H$ be the transfer over $c$ sites in these coordinates. The absolute and relative codes at the end differ by bitwise complementation $J$, so $T^c=HJ$ in the encoded basis. Consequently $T^{2c}=H(JHJ)$. On a column vector the program applies the conjugated sweep first. Conjugation simply reverses the direction of every addition. All operations stay in weight 15.

**Order.** To apply $H$ to a column, process heads in descending order. A gate with $i\ge g$ acts on two positions of the same parity. A gate with $i<g$ has one low position $i<10$ and one high position $i+c-g\ge21$. It can be delayed until after all the same-parity gates since any such gate still to come has both indices strictly below $i$. Same-parity gates of different parities commute. This proves the order used by the program, including for $JHJ$.

**Storage.** For each possible number $w$ of ones on the 16 even slots, use one rectangle whose rows list the even words of weight $w$ and whose columns list the odd words of weight $15-w$. The two lists together index every state once, giving $\binom{31}{15}=300540195$ entries in total. The permutation within each parity puts the boundary slots first to limit the number of slices. It has no effect on the operator.

Within a parity, filter the ordered list on the two prescribed bits and on the two swapped bits. The remaining bits run in the same order, giving the paired indices used for addition. The other axis is processed in independent stripes. A cross-parity gate of $H$ adds from a word with even bit one and odd bit zero into the word with even bit zero and odd bit one. This pairs weights $w+1$ and $w$. The function `slices` groups the one-bit changes into consecutive runs on each axis. Their Cartesian products cover exactly the required pairs. All pairs in a single gate have disjoint supports, so batching these updates cannot introduce a second addition at the same entry.

## 4. Verifiable upper inequality and roundoff

The first 26 sweeps are only a search. The resulting vector is rounded to a positive dyadic vector $q$, with each entry stored by a 16-bit code $d$. Its binary32 bit pattern is $80\cdot2^{23}+2^{13}d$. The code checks the encoding range and uses precisely these values as the input to the next six sweeps. There is no assertion that the power iteration has converged.

The interval calculation assumes standard IEEE 754 binary32 scalar addition, as used by NumPy for adding two float32 arrays. The program checks the format and raises on floating exceptions. In the six unscaled sweeps, the only numerical operations on the entries are copies and single additions of positive numbers. All inputs are normal. Every working entry is nondecreasing and the final bit patterns are explicitly checked to be finite positive normals. There is no dot product, cancellation, or floating reduction in this phase.

For a positive normal result, one full binary32 ulp allows the conservative inequality $\operatorname{fl}(a+b)\ge (1-2^{-23})(a+b)$. Each shear performs at most one addition per entry. Positivity propagates a componentwise bound through the product of $6\cdot 62=372$ shears. Writing $y$ for the computed vector gives

$$ B_{15}q\le (1-2^{-23})^{-372}y . $$

The final comparison uses only integers. For every entry form the 24-bit significands $m_y,m_q$ including their implicit leading ones and the biased exponents $e_y,e_q$. Set $d'=e_y-e_q-97$ and check $0\le d'\le39$. The program takes the maximum

$$ b=\max_i\left\lceil \frac{m_{y,i}2^{d'_i}}{m_{q,i}}\right\rceil. $$

The shifted numerator is less than $2^{63}$ and adding the denominator minus one fits unsigned 64-bit arithmetic. All $300540195$ ratios are covered. Thus $B_{15}q\le Rq$ for the rational number

$$ R=b\,2^{97}\left(\frac{2^{23}}{2^{23}-1}\right)^{372}. $$

Diagonal scaling by $q>0$ bounds the spectral radius by $R$. To check the printed upper endpoint $u$ the program compares $R$ with $\sum_{j=0}^{210}(186u)^j/j!$ in exact fractions. The omitted terms are positive, proving $R\le\exp(186u)$. The floating logarithm sent to standard error is diagnostic only. The local run produced $b=19761580$ and certified $u=0.451800$. The program also tests a looser fallback if needed. A run returning that looser endpoint would fail the submitted claim comparison.

## 5. Lower endpoint and reproduction

[Schrijver, *Counting 1-Factors in Regular Bipartite Graphs*, J. Combin. Theory B 72 (1998)](https://doi.org/10.1006/jctb.1997.1798) gives $P(G)\ge(5^5/6^4)^{N/2}$ on a 6-regular bipartite graph with $N$ vertices. Apply this on the usual even cubic tori and take the limit. The first 20 positive terms of the atanh series at $(3125-1296)/(3125+1296)$ prove the rounded lower endpoint using exact fractions.

Run `python -I run.py` with the repository's pinned dependencies. The last stdout line is the interval. The power vector and the saved codes use six bytes per central state, about 1.68 GiB together. The matrices are never materialized and no external data files are used.

This develops the transfer and two-cover strategy in [Qidong He (2026)](https://arxiv.org/abs/2607.28810). [PR 229032](https://github.com/lefttosolve2/open-math-agents/pull/229032) also discusses skew periods and the free-box comparison. The one-site transfer, the alternating-path argument for the middle block, and the implementation here were worked out independently of their numerical certificates. Prepared with OpenAI Codex.
