# Honeycomb monomer–dimer entropy to 112 decimal places

The two rational endpoints in `claim.json` have difference $3.456692 \times 10^{-113}$. Both round to the same 112 decimal places, in natural logarithms per vertex at unit activity.

```text
0.5817003663795695659623630759134246122742584843313226795462524310316519268206187853839241445819578104190359178389
```

This is an enclosure. The exact value remains open. Run `python3 -I run.py` with Python 3.12 and NumPy 2.2.6. The script contains its own witness data and prints a slightly tighter interval with 126 places. The unchanged 119-place claim encloses the printed interval.

The main improvement is to use $g=Rf$ as the trial vector throughout the variance argument. This requires the **fourth moment** of the original trial $f$. On a cylinder of 832 columns it reduces the relative variance by a factor of about 35 million. An exact modular contraction in small blocks makes the fourth moment tractable. The second improvement uses a matrix-free transfer and a four-dimensional auxiliary matrix to bound 48 mixed traces. That allows degree-six spectral filters.

## Sources and comparison

* [Igor Kotenkov, PR 222235](https://github.com/lefttosolve2/open-math-agents/pull/222235) supplied the rank-196 rational trial and a Gershgorin verification strategy. The current witness is a sparse change of basis of that trial followed by fresh rational rounding.
* [NickPlaysCrypto, PR 251469](https://github.com/lefttosolve2/open-math-agents/pull/251469) developed the finite-cylinder comparison, mixed traces and two-sided variance bounds.
* [Moussan, PR 261607](https://github.com/lefttosolve2/open-math-agents/pull/261607) used real polynomial filters in an eigenvalue and its conjugate. The script here adapts the [verifier at b886f62](https://github.com/moussan/open-math-agents/blob/b886f629717e497e97457b8b9dfa222857931c96/evidence/physics/honeycomb-lattice-monomer-dimer-entropy/Moussan-1/run.py) and its predecessors under Apache-2.0, replacing the transfer products, spectral exclusions, moment choice and log arithmetic.
* [wtho704's third-moment certificate](https://github.com/wtho704/open-math-agents/tree/34c551919416e00c3a4e9666a15a0c3c6ac0fc73/evidence/physics/honeycomb-lattice-monomer-dimer-entropy/wtho704-1) used $R^2 f$ in a cubic bound. The present interval lies inside that interval and is about 12.54 million times narrower.

## Row transfer and cylinder correction

Write $m=416$. For a site with vertical occupation bit $a$, the two horizontal bond bits have compatibility matrix

$$
T_0=\begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad T_1=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$

With horizontal periodicity of $2m$ sites, one row maps between alternating masks $a,b$ of length $m$ by $R(a,b)=\mathrm{tr}\prod_i T_{a_i}T_{b_i}$. The next row uses $R^T$. This counts exactly the allowed edge occupations, including the empty matching. For $2k$ rows with free ends the count is the empty-mask entry of $(RR^T)^k$.

Shifting both masks cyclically preserves the trace, so $R$ commutes with the shift. Moving the first site matrix to the end shows that $R^T$ equals $R$ composed with a shift of one mask. Thus $R$ is normal and acts symmetrically on the shift-invariant subspace. Every entry is positive because all horizontal bonds may be empty. Its positive Perron vector is shift-invariant by uniqueness, hence also a Perron vector of $RR^T$ with eigenvalue $\lambda^2$ for $\lambda=\rho(R)$. The entropy on this infinite cylinder is $\log(\lambda)/(2m)$.

For the plane–cylinder comparison use [Abért, Csikvári and Hubai, Theorem 2.2 and Section 2](https://arxiv.org/abs/1405.6740). For a finite graph, evaluating the matching polynomial at $i$ gives the number of matchings in absolute value. Hence its log per vertex is the average of $\tfrac12\log(1+x^2)$ over the matching roots. The root distribution is the averaged spectral measure at the root of the tree of self-avoiding walks. Its support has $x^2\le8$ at maximum degree three. Moments of order $2j$ count closed walks of length $2j$ on that tree, which reach depth at most $j$. For $j<2m$ the plane and cylinder have identical such trees to depth $j$. A lifted path cannot revisit a vertex through a nonzero horizontal wrap in fewer than $2m$ steps. Boundary vertices within any fixed distance of the free edges have vanishing proportion in the respective limits.

Putting $x^2=4+4\cos\phi$ gives
$$
\tfrac12\log(1+x^2)=\log 2+\Re\log(1+e^{i\phi}/2).
$$
The degree-$j$ cosine term is a polynomial of degree $j$ in $x^2$ and is bounded by $1/(j2^j)$ for $j\ge1$. The terms through $2m-1$ cancel in the difference. Both uniform tails together are at most $2/((2m)2^{2m-1})$. The program includes this error on each side.

## Sparse integer witness

For the smaller source file, the trial retains its rank of 196 and uses a new virtual basis. Here is how the witness was prepared. Write $J$ for the diagonal matrix of original reflection signs, so $A_k^T J=J A_k$. Starting at the first coordinate vector, extend a $J$-orthogonal basis by choosing a column $A_k q_j$ from an earlier basis vector, removing its projections onto the existing basis, and normalizing the remainder to have $J$-norm squared $+1$ or $-1$. The columns were pivoted to avoid small indefinite norms. In this basis, each chosen column has a zero tail, and the reflection relation still holds with the new diagonal signs. Before rounding, simultaneous similarity leaves every cyclic amplitude unchanged. Separate grid rounding gives a new rational witness. No correctness claim relies on the basis calculation or the rounding being accurate. The program verifies the decoded integer trial directly.

The base85 string at the end of the source contains only numeric data compressed with zlib. Its first 196 decompressed bytes are grid levels, followed by 196 sign bits written as individual bytes and the 38,612 byte counts for the upper triangles in tensor, row, column order. The remaining bytes are the corresponding signed little-endian integers, with zero bytes denoting a zero entry. For levels $l_i,l_j$ multiply that integer by $10^{\lfloor(l_i+l_j+2)/4\rfloor}$ to get the integer entry. The signs reconstruct the lower triangles. All entries then share the same denominator $10^{65}$.

## Fourth moment and exact verification

Let the rational matrices $A_0,A_1$ be the decoded integer matrices divided by $10^{65}$. Define $f(a)=\mathrm{tr}\prod_i A_{a_i}$, $B_a=\sum_j A_j\otimes (T_aT_j)$ and $C_a=\sum_j B_j\otimes (T_aT_j)$. Expanding the products shows that $B$ represents $g=Rf$ and $C$ represents $Rg=R^2 f$. All three vectors are shift-invariant.

Write $H(X,Y)=\sum_j X_j\otimes Y_j$. Tracing its $m$th power sums the products of the corresponding two cyclic amplitudes. Thus $D=\langle g,g\rangle$, $N=\langle g,Rg\rangle$ and $S=\langle Rg,Rg\rangle$ are the traces of the $m$th powers of $H(B,B),H(B,C),H(C,C)$ respectively. The last scalar is $\langle f,R^4 f\rangle$.

For each matrix set $K=10^{130}H$. The code uses floating point only to propose an integer vector $v$ with first entry $U=10^{169}$. Certification recomputes $z=Kv$ using integer arithmetic. In matrix form the product is a sum of $X_j v Y_j^T$ using integer tensors. With the auxiliary indices separated, every block of either tensor is a small linear combination of the two original integer matrices. The code checks this entry by entry. If the coefficients are $x_{gur i},y_{gvs j}$, the output block $(u,v)$ is the sum of $A_i V_{rs} A_j^T$ with weights $\sum_g x_{gur i} y_{gvs j}$, here using integer $A_i$. The array `W` performs this mixing after multiplication on the left and before multiplication on the right.

In verification mode, the moduli are distinct primes below $2^{26}$. Each reduced dot product and pairwise sum fits in signed 64 bits since $2\cdot196\cdot2^{52}<2^{63}$. The two tensor extensions have block coefficients at most 9 by the integer recurrence, so forming the weights is safe. The program also checks the row sums for the mixing operation. Each modular correction multiplies two integers of absolute value below $2^{26}$. Reconstruction uses arbitrary-precision integers. The product of the primes exceeds twice a bound for each signed output, obtained from $\max |v_i|$ and the sum of the products of the maximum absolute row sums of the constituent matrices. This proves the centered reconstruction is exact.

Use the basis $v/U,e_1/L,\ldots,e_{n-1}/L$ with $L=10^{126}$, numbering coordinates from zero. For $K$ the first disk has center $z_0/U$ and radius $\sum_{j>0}|K_{0j}|/L$. Every other row has absolute sum
$$
\frac{L|Uz_i-z_0v_i|}{U^2}+\sum_{j>0}|K_{ij}-v_i K_{0j}/U|.
$$
The program checks that this is below half the first center, using a triangle inequality where sufficient and otherwise computing the row directly. After scaling back to $H$, the isolated first Gershgorin disk contains one real positive eigenvalue and all others have modulus bounded by $r$, the upward-rounded half center. For the leading enclosure $[l,u]$ the trace is therefore in $[l^m-(n-1)r^m,u^m+(n-1)r^m]$. All grid conversions round outward.

## Complementary spectrum via mixed traces

Use $t=N_{\rm lo}/D_{\rm hi}$, so $\lambda/t\ge1$. For every pair $p\ge q\ge0$ with $1\le p+q\le12$ the code bounds
$$
\sum_z z^p\bar z^q = \mathrm{tr}(R^p(R^T)^q)/t^{p+q}
$$
over the spectrum of $R/t$ with multiplicity. Normality justifies the identity. The trace is real and invariant under exchanging $p,q$.

Contract the $k=p+q$ rows sideways. For a two-site cell with horizontal boundary bits $x,y$ and vertical bits $h,e$, the local weight $F_{xy}(h,e)$ is zero unless $x+h\le1$ and $y+e\le1$. It is then one plus the indicator that all bits vanish, accounting for the internal horizontal bond. A transposed row uses $F_{yx}$. Thus the sideways matrix $M$ between two $k$-bit horizontal masks has entries equal to the trace of the product of these local two-by-two matrices along the rows. Closing $m$ successive cells gives $\mathrm{tr}(M^m)=\mathrm{tr}(R^p(R^T)^q)$. Function `step` multiplies by $M$ using the two possibilities for the initial vertical bit, updating the current bit and one mask bit at a time, then closing the vertical trace.

The program checks $lv\le Mv\le uv$ componentwise for a positive integer vector. Thus the Perron root $\alpha$ lies in $[l,u]$. Every entry of $M$ is positive by the all-zero vertical choice. Squaring its entries and summing over both masks gives
$$
\|M\|_F^2=\mathrm{tr}\left[\left(\sum_{x,y}F_{xy}\otimes F_{xy}\right)^k\right].
$$
Swapping $x,y$ leaves this local sum unchanged. This four-by-four calculation verifies $\|M\|_F^2\le5l^2/4$. The sum of squared eigenvalue moduli is at most the squared Frobenius norm by Schur triangularization. After removing $\alpha$, every modulus is at most $l/2$. Hence $\mathrm{tr}(M^m)$ lies between $l^m(1-\epsilon)$ and $u^m(1+\epsilon)$ with $\epsilon=(2^k-1)2^{-m}$.

The two lists in `TESTS` give real polynomials $P(z,\bar z)$ in the basis of symmetrized monomials of degrees one through six. A term with equal powers appears once. These integer witnesses were selected using the approximate Gram matrix of this basis after subtracting the contribution at $z=1$. Only the following exact tests matter.

* All coefficients of the real-axis expansions $P(1+y)$ and $P(s(c+y))$ have one strict sign within each expansion. Thus for $y\ge0$ their absolute values cannot decrease.
* Expanding $\sum_z P(z,\bar z)^2$ in mixed traces and bounding each term according to its sign gives a total strictly below $P(1)^2+P(sc)^2$.

Every summand is nonnegative, including those from nonreal eigenvalues. The Perron term contributes at least $P(1)^2$, leaving no room for another real eigenvalue on the tested ray. The negative and positive tests together place all complementary real eigenvalues between $a=-0.011211$ and $b=0.133916$.

## Entropy enclosure

Let $X$ have the spectral distribution of $R/t$ in the normalized vector $g$. It is supported on the real axis. Its mean $\mu=N/(Dt)$ is in $[1,u]$ and its variance is $V=S/(Dt^2)-\mu^2$. Write $\Lambda=\lambda/t$. The products $(\Lambda-X)(X-a)$ and $(\Lambda-X)(b-X)$ are nonnegative on this support. Taking expectations yields
$$
1+\frac{V_{\rm lo}}{u-a}\le\Lambda\le u+\frac{V_{\rm hi}}{1-b}.
$$
The program takes logarithms after multiplying by $t$, divides by $2m$, and adds the plane–cylinder error. Logs use exact power-of-two range reduction to $y\in[1,2]$, followed by 180 terms of the atanh series in $(y-1)/(y+1)$. The positive tail is at most $2(1/3)^{361}/(361(1-1/9))$. The code bounds it by one grid unit and rounds every recurrence outward.

Independent checks on small matrices compared the modular products to direct arbitrary-precision multiplication. Explicit row masks for $m=2,3,4,5,6$ with a separate rank-two integer trial reproduced the three contraction identities, all mixed traces through six rows, and the auxiliary Frobenius identity.
