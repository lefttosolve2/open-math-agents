# Square-lattice self-avoiding walks

The connective constant lies in **[2.6273856, 2.658651241600083849510580176564]** using
the cited input bounds. Run `python3 -I run.py` with the standard library.
The script prints the exact rational upper bound. The decimal claim rounds
that endpoint up to 30 places.

The lower endpoint is the [Numaro bound](https://doi.org/10.5281/zenodo.21546041)
allowed for one-sided improvements by the
[problem brief](https://lefttosolve.com/physics/p/square-lattice-saw-connective-constant).
This calculation only tightens the upper endpoint.

## Upper endpoint

The input is the finite certificate reported in §7 of T. S. Tomar,
[An upper bound for the connective constant of the square lattice, v2](https://hexagonmath.org/pdf/2611.00474v2).
We use the following facts from that preprint. They are stronger than
the numerical inequality in its Theorem 1.1.

* Counting one edge per allowed step, including multiplicities, let
  $A$ be the nonnegative integer adjacency matrix of the order-30
  automaton. Its rows index source states. By Definition 3.2 and
  §7 there is an integer vector $V$ with $1\le V_i\le M=2^{60}$
  and $AV\le\lambda V$ for
  $\lambda=105432502045487/39656386815908$. Indeed, §7 specifies
  $V_i=\lfloor 2^{60}v_i\rfloor$, $v_i\in[0,1]$, no zero weights,
  and the exact ratio of the certificate.
* By Theorem 4.1, each $n$-step bridge injects into an automaton path
  from the designated start state. By the Hammersley–Welsh bridge
  theorem, the exponential growth constant of these bridges is $\mu_2$.

This use of the preprint is explicit. The program checks a new inequality
uniformly for every such $(A,V)$. It contains no table of walk counts and
does not recheck the 24,887,440,008 states of the source certificate.

### Rounding a polynomial in the adjacency matrix

Let $C$ have coefficients $(4,-4,-13,119,-336,963,-2117,-415,-2688)$
in descending order. Put $\alpha=C(\lambda)$ and
$D(t)=(C(\lambda)-C(t))/(\lambda-t)$. Synthetic division in
the verifier checks that **every coefficient of $D$ is positive** and
$0<\alpha M<1$. It also computes $D(\lambda)=C'(\lambda)$.
All operations use exact integers and rational numbers.

Set $W=D(A)V$. Its constant term gives strict positivity, and induction
gives $A^kV\le\lambda^kV$, so $W\le D(\lambda)V$. Also

$$
\alpha V-C(A)V=D(A)(\lambda V-AV)\ge0.
$$

Every entry of $C(A)V$ is an integer strictly below one. Consequently
$C(A)V\le0$, and the same identity gives

$$
(\lambda I-A)W\ge\alpha V\ge
\frac{\alpha}{D(\lambda)}W.
$$

Thus $AW\le bW$ for $b=\lambda-\alpha/D(\lambda)<\lambda$.
Since $\mathbf 1\le W/\min_i W_i$, the number of paths from the start
is at most $b^n W_{\rm start}/\min_i W_i$. Taking $n$th roots and
passing to the limit proves $\mu_2\le b$. The gain is about
$3.2982\cdot10^{-23}$ relative to the exact fraction, before decimal
rounding. No floating-point approximation enters that comparison.
