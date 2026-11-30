# A086811 nonnegativity: an exact logarithmic reduction and positive components

Date: 2026-11-30 UTC. Repository scope: `tharunekam/open-math-agents` only. This is complementary mathematical research, with no remote writes, target claims, or Lean execution.

## What has been established

This report gives an exact decomposition of the catalog quantity into contributions indexed by an even number of logarithmic factors, or equivalently the number of cycles in an integer partition. It proves two unconditional statements:

1. The quadratic contribution is strictly positive for every index `n>=2`, with an explicit lower bound.
2. For every even `r>=2` and every integer `e` with `0<=e<=6`, the complete contribution with `r` cycles at index `n=r+e` is strictly positive.

The second statement is an infinite family, proved by valuation inequalities and an eleven-pattern identity. It is not inferred from finite checking. In particular, the condition includes `n>=r`; a condition expressed only using truncated natural subtraction would be insufficient.

The report also gives exact counterexamples to several tempting stronger claims: individual partition terms, individual even mixed moments, weighted cross moments of squared-log coefficients, and several natural support groupings can be negative. Finally, it states the precise remaining aggregate inequality that would imply the catalog's nonnegativity conjunct.

**This does not prove nonnegativity for every index, does not close the catalog conjunction, and makes no novelty or Lean-verification claim.** The source audit records nonnegativity as conjectural in the retrieved primary paper and OEIS; a bounded search finding no later proof is not an exhaustive claim about the literature.

## 1. Exact catalog normalization

Use the catalog definition

\[
P_n=\prod_{p\le n}p,\qquad M_n=nP_n,\qquad
b(n,q)=\frac12\sum_{d\mid M_n}\frac{M_n}{d}
\bigl([X^n]\Phi_d+[X^n]\Phi_{dq}\bigr),
\]

where prime products are over primes, `n>=2`, and `q>n` is prime. Define

\[
F_d(X)=\prod_{a\mid d}(1-X^a)^{\mu(d/a)}.
\]

Then `F_1=1-X=-Phi_1`, and `F_d=Phi_d` for `d>1`. The earlier integrality review proves the exact coefficient identity

\[
2b(n,q)=M_n\sum_{d\mid M_n}\frac{[X^n](F_d+F_d^{-1})}{d}.
\tag{1}
\]

For completeness, all prime factors of `d|M_n` are at most `n`, so `q` does not divide `d`. The identity `F_{dq}(X)=F_d(X^q)/F_d(X)` and `q>n` give the reciprocal coefficient in (1). The exceptional sign at `d=1` is harmless at degrees `n>=2`, where both linear polynomials have zero coefficient. No claim at `n=1` is imported from this conversion.

Put

\[
S_n=\prod_{p\le n}(1+1/p),\qquad
e_n=\frac{b(n,q)}{n\prod_{p\le n}(p+1)}.
\]

Equation (1) gives the entirely finite rational definition

\[
e_n=\frac1{2S_n}\sum_{d\mid M_n}\frac{[X^n](F_d+F_d^{-1})}{d}.
\tag{2}
\]

The scaling from `e_n` to `b(n,q)` is strictly positive. Thus the two nonnegativity statements are equivalent. The symbol `e_n` agrees with the historical scaled-average normalization, but the proofs below use (2), so no passage to an analytic average or unproved limiting interchange is needed.

## 2. An exact decomposition by the number of logarithmic factors

Define the integer Ramanujan sum arithmetically by

\[
c_d(k)=\sum_{a\mid\gcd(d,k)}a\mu(d/a).
\]

The formal logarithm in `Q[[X]]` gives

\[
L_d(X):=\log F_d(X)
=-\sum_{k\ge1}\frac{c_d(k)}kX^k.
\tag{3}
\]

This follows directly by expanding each `log(1-X^a)`; every positive-degree coefficient uses a finite sum.

Since

\[
\frac{F_d+F_d^{-1}}2
=\sum_{j\ge0}\frac{L_d^{2j}}{(2j)!},
\]

only even numbers of logarithmic factors occur. A partition `lambda` of `n` has positive parts `k_1,...,k_r` and multiplicities `m_j`; write

\[
z_\lambda=\prod_{j\ge1}j^{m_j}m_j!.
\]

For an even number `r` of parts, define the normalized finite moment

\[
\mathcal M_n(k_1,\ldots,k_r)
=\frac1{S_n}\sum_{d\mid M_n}\frac1d
\prod_{i=1}^r c_d(k_i).
\tag{4}
\]

The finite coefficient formula for the exponential, including its multiplicity factorials, yields

\[
e_n=\sum_{\substack{2\le r\le n\\r\text{ even}}}Q_{r,n},\qquad
Q_{r,n}=\sum_{\substack{\lambda\vdash n\\\ell(\lambda)=r}}
\frac{\mathcal M_n(\lambda)}{z_\lambda}.
\tag{5}
\]

The signs from (3) disappear because `r` is even. The factor `1/r!` in the exponential becomes `1/prod(m_j!)` after grouping ordered tuples into partitions; there is no extra `r!` in (5).

## 3. The local moment product, with its truncation justified

For a prime `p`, let

\[
m=\min_i v_p(k_i),\qquad s=\#\{i:v_p(k_i)>m\}.
\]

For `a>=1`, the prime-power Ramanujan values are

\[
c_{p^a}(k)=
\begin{cases}
p^{a-1}(p-1),&a\le v_p(k),\\
-p^{a-1},&a=v_p(k)+1,\\
0,&a\ge v_p(k)+2.
\end{cases}
\]

They follow immediately from the definition of `c_d`. Multiplicativity in `d` factors (4) into local sums. Because `sum k_i=n`, one has `m<=v_p(n)`. Therefore the upper exponent `v_p(M_n)=v_p(n)+1` includes all potentially nonzero terms `a<=m+1`. Terms with `a>=m+2` vanish because at least one part has valuation exactly `m`. This is the reason no prime-power truncation error occurs.

The local factor is consequently

\[
J_p(k_1,\ldots,k_r)
=\frac{p}{p+1}\sum_{a=0}^{m+1}\frac1{p^a}
\prod_i c_{p^a}(k_i).
\]

For `1<=a<=m`, every factor is a totient value. For `a=m+1`, exactly `r-s` factors carry a negative sign. Since `r` is even, that sign is `(-1)^s`. Thus

\[
\boxed{
J_p=
\frac{p+(p-1)^r\displaystyle\sum_{t=0}^{m-1}p^{t(r-1)}
+(-1)^s(p-1)^s p^{m(r-1)}}{p+1}.
}
\tag{6}
\]

The sum is empty when `m=0`. If `p` divides no part, then `m=s=0` and `J_p=1`. Hence

\[
\boxed{
\mathcal M_n(k_1,\ldots,k_r)
=\prod_{p\mid\operatorname{lcm}(k_1,\ldots,k_r)}J_p(k_1,\ldots,k_r).
}
\tag{7}
\]

The right side depends on the tuple, with `n=sum k_i` understood. Formula (7) is an exact finite rational identity, not an asymptotic or independence approximation.

## 4. Unconditional positivity of the quadratic contribution

Take two positive parts `k,l`. At each prime, either their valuations are equal, so `s=0`, or unequal, so `s=1`. Summing the geometric series in (6) gives

\[
J_p(k,l)=
\begin{cases}
\dfrac{p^{m+1}+1}{p+1},&v_p(k)=v_p(l)=m,\\[4pt]
\dfrac1{p+1},&v_p(k)\ne v_p(l).
\end{cases}
\tag{8}
\]

For the unequal case the numerator simplifies to

`p+(p-1)(p^m-1)-(p-1)p^m=1`.

For the equal case it simplifies to

`p+(p-1)(p^m-1)+p^m=p^(m+1)+1`.

Every factor is strictly positive. Rewriting the two-cycle partition sum as an ordered sum,

\[
Q_{2,n}=\frac12\sum_{k=1}^{n-1}
\frac{\mathcal M_n(k,n-k)}{k(n-k)}>0\qquad(n\ge2).
\tag{9}
\]

At `n=2`, the value is `1/2`. For `n>=3`, retain the two distinct ordered terms `k=1` and `k=n-1` to obtain the explicit lower bound

\[
\boxed{
Q_{2,n}\ge
\frac1{(n-1)\displaystyle\prod_{p\mid n-1}(p+1)}>0.
}
\tag{10}
\]

Indeed, in the pair `(1,n-1)`, every prime dividing `n-1` has unequal valuations and contributes `1/(p+1)`.

This is a positive component of `e_n`. It is not by itself a lower bound on `e_n`, since higher-cycle components have not all been proved nonnegative.

## 5. Universal positivity for `n=r+e`, `0<=e<=6`

### 5.1 Excess at most five

Assume `r>=4` is even and `sum k_i=n`. If `s` in (6) is even, its numerator is strictly positive. If `m=0` and `s` is odd, then:

- For `s=1`, the numerator is `1`.
- For `p=2`, the numerator is also `1`.
- The remaining possibility has `p>=3` and `s>=3`. Those `s` parts are multiples of `p`, giving `n>=r+s(p-1)>=r+6`.

If `m>=1` and `s` is odd, then `s>=1`, all `r` parts are at least `p^m`, and the `s` larger-valuation parts are at least `p^(m+1)`. Hence

\[
n\ge p^m\bigl(r+(p-1)s\bigr)\ge2(r+1)\ge r+6.
\]

Therefore, when `n=r+e` with `0<=e<=5`, every local factor is strictly positive. Every moment in (5) is then strictly positive, and a partition with `r` positive parts exists because `n>=r`. Thus `Q_{r,n}>0` throughout this strip. The case `r=2` follows from Section 4.

The restriction is sharp for **individual moments**: for every even `r>=4`, the tuple consisting of three 3s and `r-3` ones has `n=r+6` and moment `-5/4`. The complete sum can nevertheless be positive.

### 5.2 Excess exactly six: the eleven-pattern identity

Write a partition with `r` parts and sum `r+6` as `r-s` ones and `s` non-one parts. Subtracting one from each non-one part gives a partition of 6, so exactly the eleven patterns in the table occur.

When at least one 1 is present, every local minimum valuation is zero. In this case (6) is independent of `r` (provided `r` is even), and the table lists the contribution before multiplying by `1/(r-s)!` for the ones.

| Non-one parts | s | Generic coefficient |
|---|---:|---:|
| 7 | 1 | 1/56 |
| 6, 2 | 2 | 1/48 |
| 5, 3 | 2 | 1/360 |
| 4, 4 | 2 | 1/32 |
| 5, 2, 2 | 3 | 1/240 |
| 4, 3, 2 | 3 | 1/96 |
| 3, 3, 3 | 3 | -5/648 |
| 4, 2, 2, 2 | 4 | 1/192 |
| 3, 3, 2, 2 | 4 | 7/576 |
| 3, 2, 2, 2, 2 | 5 | 1/4608 |
| 2, 2, 2, 2, 2, 2 | 6 | 1/46080 |

Every entry follows from (6)–(7) divided by `prod k^(m_k) m_k!` for the non-one parts. For example, the only generic negative row is `(3,3,3)`, whose moment is `-5/4` and whose denominator is `3^3*3!=162`.

Group rows by `s`, and call their sums `B_s`. The results are

\[
(B_1,B_2,B_3,B_4,B_5,B_6)
=\left(\frac1{56},\frac{79}{1440},\frac{89}{12960},
\frac5{288},\frac1{4608},\frac1{46080}\right).
\tag{11}
\]

In particular,

\[
\frac1{240}+\frac1{96}-\frac5{648}=\frac{89}{12960}>0.
\]

For every even `r>=8`, there are at least two ones in every pattern, so the generic table is exact and

\[
Q_{r,r+6}=\sum_{s=1}^6\frac{B_s}{(r-s)!}>0.
\tag{12}
\]

Two small cycle counts require explicit treatment of patterns without ones:

- At `r=4`, the only pattern with a nontrivial common divisor is `(2,2,2,4)`. Its true moment is `-5/3`, instead of the generic value `1`. Its contribution changes by `-1/72`. The generic `s=4` sum is therefore replaced by `5/288-1/72=1/288>0`; the other applicable `B_s` remain positive. Consequently `Q_{4,10}>0`.
- At `r=6`, the only pattern without ones is `(2,2,2,2,2,2)`. Its true moment is `35/3`, instead of `1`, adding `1/4320>0` to (12). Thus `Q_{6,12}>0`.

These exhaust the exceptions: if `r>=8`, then `r+6<2r`, so some part must be 1. At `r=4`, a common odd prime would force the sum to be at least 12, and the only all-even four-part partition of 10 is `(2,2,2,4)`. At `r=6`, six parts at least two summing to 12 must all equal two.

Combining Sections 4 and 5 proves the universal theorem

\[
\boxed{
r\ge2\text{ even},\quad0\le e\le6
\quad\Longrightarrow\quad Q_{r,r+e}>0.
}
\tag{13}
\]

As a finite-index corollary, every component in (5) is positive for `2<=n<=10`, so `e_n>0` and hence `b(n,q)>0` throughout those indices. The general theorem (13) concerns components for arbitrarily large `n`, not the entire sum at those large indices.

## 6. Precise remaining inequality

Separate the known positive terms from the unresolved terms:

\[
\begin{aligned}
\mathcal P_n&=Q_{2,n}
+\sum_{\substack{4\le r\le n\\r\text{ even}\\n-r\le6}}Q_{r,n}>0,\\
\mathcal R_n&=\sum_{\substack{4\le r\le n-7\\r\text{ even}}}Q_{r,n}.
\end{aligned}
\]

Empty sums are zero. Equations (2) and (5) show exactly that

\[
b(n,q)\ge0\quad\Longleftrightarrow\quad
\mathcal R_n\ge-\mathcal P_n.\tag{14}
\]

A more explicit sufficient condition, using only the quadratic lower bound, is

\[
\boxed{
\sum_{\substack{4\le r\le n-7\\r\text{ even}}}Q_{r,n}
\ge-\frac1{(n-1)\prod_{p\mid n-1}(p+1)}
\qquad(n\ge3).
}
\tag{15}
\]

Proving all `Q_{r,n}>=0` is sufficient but stronger than (14) or (15). It remains a candidate route, not an established theorem. A concrete next subproblem is an all-index bound for `Q_{4,n}`, whose local summands and exact normalization are now fixed. An induction on `r` cannot simply assume positivity of the intermediate mixed moments or weighted cross moments of squared-log coefficients, because the counterexamples below disprove those claims.

## 7. Exact obstructions to simpler routes

### 7.1 Ordinary partition or support positivity fails

In the ordinary coefficient expansion, the partition `(2,1)` at index 3 contributes `-1/3` to `e_3`, whereas `(1,1,1)` contributes `1/2`. The sum is `e_3=1/6`. The negative term is alone in its support and lcm group, so grouping only by support or lcm does not repair the sign.

More generally, for an ordinary partition with support lcm `L` and gcd `G`, its contribution is

\[
\frac{A_\lambda(L)}{2G\prod_{p\mid L/G}(p+1)}
\]

when `L/G` is squarefree, and zero otherwise. The positive factor obtained in the integrality pairing multiplies `A_lambda(L)`, which can be negative. Parity therefore supplies no sign conclusion.

### 7.2 Even mixed moments can be negative

The formula (6) gives

\[
\mathcal M(1,3,3,3)=-\frac54,\qquad
\mathcal M(2,2,2,4)=-\frac53.
\tag{16}
\]

For the first tuple, the sole nontrivial local factor is `(3-2^3)/4`. For the second it is `(2+1-2^3)/3`.

Both tuples occur in `Q_{4,10}`. Their combined contribution is `-85/5184`, but the **complete** nine-partition sum is

\[
Q_{4,10}=\frac{7393}{181440}>0.
\]

Thus their negativity disproves termwise moment positivity, not fixed-cycle-count positivity.

### 7.3 Weighted cross moments of squared-log coefficients can be negative

Define

\[
K_{a,b}=\frac1{S_{a+b}}\sum_{d\mid M_{a+b}}\frac1d
\bigl([X^a]L_d^2\bigr)\bigl([X^b]L_d^2\bigr).
\]

This weighted cross moment is uncentered, and the weights `1/(d*S_(a+b))` need not sum to one. No subtraction of marginal means is performed.

Direct expansion using (7) gives

\[
\begin{aligned}
K_{4,6}
&=\frac1{90}+\frac1{24}-\frac5{54}
+\frac1{60}-\frac5{48}+\frac7{144}\\
&=-\frac{17}{216}<0.
\end{aligned}
\tag{17}
\]

The six terms come from multiplying

`[X^4]L_d^2=(2/3)c_d(1)c_d(3)+(1/4)c_d(2)^2`

and

`[X^6]L_d^2=(2/5)c_d(1)c_d(5)+(1/4)c_d(2)c_d(4)+(1/9)c_d(3)^2`.

An induction based on entrywise nonnegative weighted cross moments of coefficients of powers of `L_d` therefore fails already at total degree 10.

### 7.4 Fixing the number of one-cycles also fails

At excess 7, group the patterns with exactly four non-one parts, and at least one one-cycle. The three non-one patterns and their generic contributions are

\[
(2,2,2,5):\frac1{4320},\quad
(2,2,3,4):\frac1{1152},\quad
(2,3,3,3):-\frac5{3888}.
\]

Their sum is `-29/155520`. Therefore, for every even `r>=6`, the contribution to `Q_{r,r+7}` from exactly `r-4` ones is

\[
-\frac{29}{155520(r-4)!}<0.
\tag{18}
\]

This is an infinite family of negative grouped contributions. It does not say that the full `Q_{r,r+7}` is negative; further grouping across different numbers of one-cycles is necessary.

### 7.5 A fixed squarefree lcm/gcd sign rule fails

For a squarefree `R`, let `H_R(X)` collect ordinary partition contributions `A_lambda(R)` whose support has gcd 1 and lcm `R`. Put `D_h=F_h+F_h^{-1}-2`. Inclusion-exclusion on the support's gcd and lcm gives the exact identity

\[
H_R(X)=\sum_{h\mid R}\mu(R/h)
\sum_{g\mid R/h}D_h(X^g).
\tag{19}
\]

One obtains this by restricting allowed parts to `g|part|l`; after rescaling, their symmetric two-sign product is `D_{l/g}(X^g)`. The coefficient for this restriction is `mu(g)mu(R/l)`, which equals `mu(R/h)` after writing `l=gh`. Subtracting the constant 2 avoids an empty-partition ambiguity.

For prime `p`, direct calculation gives

\[
H_p(X)=-X^{p+1}\left(\frac1{1-X}+\frac1{1-X^p}\right).
\]

This suggests the sign rule `mu(R)H_R>=0` coefficientwise, but that rule is false:

\[
[X^{30}]H_{105}=1\quad(\mu(105)=-1),\qquad
[X^{33}]H_{210}=-2\quad(\mu(210)=1).
\tag{20}
\]

The certificate checks each identity both using (19) and by reconstructing the original partition group. These counterexamples preclude treating the squarefree support groups as an alternating sequence of positive coefficient series without additional corrections.

## 8. Reproducibility and evidence boundaries

Run:

```bash
python3 certificates.py
```

The script imports `explore_groups.py`, uses only Python's standard library, and writes `certificates.json`. Its successful run checks:

- 254 even-cycle partition moments for indices `2..14` against their unfactored normalized finite divisor definition, involving 21,841 divisor products.
- Equality of the full cycle decomposition, the ordinary signed-partition formula, and the catalog's direct truncated coefficient sum for those same indices.
- 144 instances of the independently simplified quadratic local product.
- All eleven rational rows, grouped coefficients, and exceptional corrections used in the excess-six theorem.
- Exact formula checks at several cycle counts, without treating those samples as the universal proof.
- Every negative moment, weighted cross moment, excess-seven grouping, and lcm/gcd counterexample stated above.

Separate exploratory reports recorded nonnegative fixed-even-cycle sums through index 30, at indices 36, 40, 45, 50, 55, 60, for the complete fourth-cycle sum at every index `4..100`, and for the sixth-cycle sum at 50, 60, 70, 80, 90, 100. Those bounded searches found no counterexample to full fixed-cycle-count positivity. They do not establish it and are not used as premises of Sections 3–6.

## 9. Sources and handoff

The cyclotomic/Möbius normalization, Ramanujan logarithmic identity, and signed ordinary-partition averages can be compared with Gallot, Moree, and Hommersom, [Value distribution of cyclotomic polynomial coefficients](https://arxiv.org/pdf/0803.2483), especially the preliminaries and Theorems 3–4. Its Conjecture 1 separates average nonnegativity from the disproved see-saw pattern.

Gong's [2009 publisher abstract](https://www.sciencedirect.com/science/article/pii/S0022314X0900136X), DOI `10.1016/j.jnt.2009.04.008`, establishes prior art for integrality and eventual divisibility. It is not being used as a positivity proof. [OEIS A086811](https://oeis.org/A086811/internal) still presents nonnegativity as conjectural in the retrieved entry, while its integrality sentence is stale. These observations justify the stated research boundary but are not an exhaustive current-literature theorem.

The next owner can use the local identity (6) as the exact algebraic interface, the quadratic theorem (9)–(10) and strip theorem (13) as established components, and the remaining inequality (14) or sufficient bound (15) as a sharply stated obligation. The counterexamples (16)–(20) identify stronger intermediate claims that must not be assumed.
