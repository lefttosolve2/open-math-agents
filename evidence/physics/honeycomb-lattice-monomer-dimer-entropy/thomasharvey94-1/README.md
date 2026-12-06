# Honeycomb monomer–dimer entropy at unit activity

Counting every matching, including the empty one, the entropy in natural logarithms per vertex satisfies

$$
0.5817003663795695659602685917
\le h_{\rm hc}\le
0.5817003663795695659623661234 .
$$

The width is $2.0975317\times10^{-21}$. This fixes the value rounded to 20 decimal places, $0.58170036637956956596$. It gives a benchmark for tensor-network simulations of single-site and nearest-neighbour pair occupation on a honeycomb lattice.

The previous public certificate from **jh005479-sudo** used 20 and 22 rows and obtained a width of $4.7\times10^{-16}$. We use 22 and 24 rows, two integer limbs per entry, and spectral comparisons with 96 fractional bits. The interval is more than 224,000 times narrower. The published matching-moment bound from Abért, Csikvári and Hubai has width $3.12\times10^{-9}$. The new interval lies inside the numerical uncertainty band reported by Li, Liu and Wang. [Public certificate](https://github.com/lefttosolve2/open-math-agents/pull/155925#issuecomment-7280864189) · [Abért et al., Table 1](https://arxiv.org/pdf/1405.6740#page=15) · [Li et al.](https://arxiv.org/abs/2609.07899)

Let $h$ be the limit of the natural logarithm of the matching count per vertex on free honeycomb rectangles. The verification uses a cylinder with paired rows and free columns. The cylinder inequality and the local transfer matrix are due to [jh005479-sudo's public certificate](https://github.com/jh005479-sudo/open-math-agents/blob/41b5c2b175d7910d81857fa3e8700f6a49ebd81b/research-previews/physics/honeycomb-monomer-dimer/README.md). The arithmetic below gives an independently checkable refinement by carrying two integer limbs and checking dyadic spectral inequalities directly.

## The strip inequality

Use the brick-wall model with every horizontal edge and with a vertical edge from $(i,j)$ to $(i+1,j)$ whenever $i+j$ is even. Let $Z_{2n,m}$ count matchings on the cylinder with $2n$ periodic rows and $m$ free columns.

Across a row, incoming and outgoing masks use opposite column parities. The row transfer $R_m(A,B)$ counts matchings of the horizontal path with the masked vertices removed. The next row uses $R_m^{\mathsf T}$, so $Z_{2n,m}=\operatorname{tr}(Q_m^n)$ for $Q_m=R_mR_m^{\mathsf T}$. The eigenvalues of $Q_m$ are nonnegative, and with $\lambda_m=\rho(Q_m)$ this gives

$$Z_{2n,m}/Z_{2n-2,m}\le\lambda_m\le (Z_{2n,m})^{1/n}.$$

The free-strip partition function for $2s$ rows is the empty-mask entry of $Q_m^s$. Since $Q_m$ is positive, free-strip entropy per vertex is $h_m=\log(\lambda_m)/(2m)$. The joint free-rectangle limit exists and $h_m\to h$ along even $m$. Indeed, partition a wide rectangle into width-$m$ strips and a remainder of width below $m$. Removing the horizontal seam edges changes log count by at most $\log 2$ per removed edge, since adding one edge at most doubles the count. At fixed even $m$ the strips have the same parity and the normalized seam cost is at most $\log 2/m$. The normalized remainder vanishes as the total width increases. The liminf and limsup for joint height and width growth both lie in $[h_m,h_m+\log 2/m]$ for every even $m$, proving the claim.

Across a column, the $n$ within-column vertical edges pair consecutive rows. The pairing on the next column shifts by one and wraps at the cylinder seam. The transfer on each such pair is

$$K=\begin{pmatrix}2&1&1&1\\1&0&1&0\\1&1&0&0\\1&0&0&0\end{pmatrix}.$$

The four states are the empty mask, each singleton in turn, and the full pair. The incoming and outgoing masks must be disjoint. Every disjoint transition admits the empty vertical choice, and the transition from empty to empty additionally admits the vertical edge. Write $E_n,O_n$ for the products of these gates on the two pairings, and $r_n=\rho(O_nE_n)$. The even-length cylinder count is the empty-mask entry of the corresponding double-column power. Both product orders are positive by using the intermediate empty state, and their spectral radii are the same. Thus $Z_{2n,m}^{1/m}\to\sqrt{r_n}$ along even $m$. Applying this to both row-direction bounds yields

$$\frac14\log(r_n/r_{n-1})\le h\le \frac1{4n}\log r_n.$$

## Outward integer transfers

Conjugate both column transfers by the same diagonal matrix $D(S,S)=2^{|S|}$. Each gate then maps $(a,b,c,d)$ to

$$(2a+b/2+c/2+d/4,\ 2a+c,\ 2a+b,\ 4a).$$

The code stores $v=Bv_{\rm hi}+v_{\rm lo}$ with $B=2^{48}$, $0\le v_{\rm lo}<B$. It divides the gate by $2^p$, recording $p\in\{1,2\}$ for each gate. For example, its first component divides $8a+2b+2c+d$ by $2^{p+2}$. Downward rounding uses the quotient directly. Upward rounding adds one less than the divisor to the numerator before taking the quotient. If $H$ is the largest input high limb, the high part of the raw numerator is at most $13H$, and the corresponding low part including rounding offset is below $14B$. Normalizing the numerator therefore adds at most 13 to the high limb. The code checks $13H+13<2^{64}$, and raw low arithmetic fits in 64 bits since $14B<2^{64}$. These bounds also cover the three other output components.

The initial rounded iterations choose a positive integer witness $f$. To certify it, two fresh sweeps start from the identical witness and round every gate in the same direction. Positive coefficients preserve componentwise inequalities, so restoring each sweep's recorded powers of two brackets $Mf$ for $M=D O_n E_n D^{-1}$. If positive scalars $L,U$ satisfy $Lf\le Mf\le Uf$ componentwise, then iterating both inequalities on this positive vector gives $L\le \rho(M)\le U$.

## Exact ratio comparison

The code proposes integer endpoints $q$ for the scaled component ratios with denominator $2^b$. It checks every coordinate using directed integer inequalities. With numerator $N$ and denominator $F$, the lower test is $qF-2^bN-1<0$, and the upper test is $qF-2^bN\ge0$. The extra unit in the lower test allows equality.

Set $C=2^{24}$. The two stored limbs split into five base-$C$ digits. The proposed $q$ similarly splits into base-$C$ digits, and multiplication by $2^b$ shifts by exactly $b/24$ places. At digit $j$ the program adds the appropriate products of digits of $q$ and $F$, subtracts the shifted digit of $N$, and divides the running carry by $C$ with rounding toward negative infinity. By induction, after $j$ places the carry equals the floor of the processed signed integer divided by $C^j$. After all places, its sign determines the required inequality. At most five digit products, each below $2^{48}$, enter a single place, so all signed intermediates fit in 64 bits. The endpoint is accepted only if all component comparisons succeed. The estimated ratio used to propose an endpoint does not affect the proof.

## Rational logarithms

For $x\ge1$ write $x=2^k y$, $1\le y\le2$, and let $t=(y-1)/(y+1)$. The first 32 terms of $2\sum_{j\ge0}t^{2j+1}/(2j+1)$ give a rational lower bound on $\log y$. Its omitted tail is nonnegative and at most $2t^{65}/[65(1-t^2)]$. Apply the same bounds to $\log2$, combine with the strip inequality, and round the final decimals outwards.

## Reproduction

Run `python -I run.py` with Python 3.12 and NumPy. The verifier constructs each positive witness from scratch, uses 26 double-column iterations, and prints the two outward-rounded endpoints as exact decimal strings. The lower entropy bound uses the lower bound for $r_{12}$ and the upper bound for $r_{11}$. The upper entropy bound uses the upper bound for $r_{12}$. As development checks, direct matching counts at small sizes agreed with both the row traces and column transfers. Separate arbitrary-precision calculations checked wraparound indexing, directed pair outputs and the signed ratio comparisons.

