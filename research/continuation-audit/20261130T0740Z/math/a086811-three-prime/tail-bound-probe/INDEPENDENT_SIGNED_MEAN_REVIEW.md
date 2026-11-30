# Independent full-prime review of two signed-kernel budgets

The adjacent exact replay checks the proposed inequalities at precisely
106 and 466, with small literal normalization checks at 2,4,6,8.
The completed receipt records PASS only after every equality and strict
inequality below has been recomputed. No broader interval is evaluated
as a claimed result, and no new canonical coefficient is certified.

## Formula and normalization

The source signed mean has the full squarefree-divisor expression

    f_n = (1/(2 Z(P_n))) sum_{d|P_n} mu(d)(a_d(n)-c_d(n))/d,

where P_n is the product of every prime at most n, including 2, and
C_1=1-x. This is the same primary-source formula already checked in
the literature and prime-tail packets. Put

    R_d = product_{j|d} (1-x^j)^mu(j) = C_d^mu(d).

Then mu(d)(C_d-C_d^{-1})=R_d-R_d^{-1}, for both signs of mu(d).
Partition the primes at sqrt(n), write d=bL with b supported on the
small primes, and note that products of two distinct large primes
exceed n. Through degree n,

    R_d = R_b product_{p|L} R_b(x^p)^{-1}.

Consequently the normalized divisor averages of R_d and R_d^{-1}
are obtained from the two opposite mixtures

    R_b product_{p large} (p+R_b(x^p)^{-1}),
    R_b^{-1} product_{p large} (p+R_b(x^p)),

weighted by product of the missing small primes and divided by
product_{p<=n}(p+1). Their half-difference is f_n and their half-sum
is the squarefree mean h_n. This is an application of the pinned
existing U/V factorization. It retains all primes and is not an
arbitrary finite-modulus approximation.

The author's calculation uses odd primes with a factor 1/6 for f_n.
This reviewer includes 2 in the actual mixture. At an even degree the
full-prime normalized R average is (2R_odd+I_odd)/3, while its reciprocal
average is (R_odd+2I_odd)/3. This follows from
R_{2d}(x)=R_d(-x)^{-1} for odd d, including d=1. The half-difference
is therefore (R_odd-I_odd)/6, and the half-sum is (R_odd+I_odd)/2.
The replay verifies both equalities numerically at each target.

## Independence and exact comparisons

No author implementation is imported or executed. The script imports
only the frozen prior independent interval review's signed Newton core
and descending-mixture routines. Those routines reconstruct the series
from integer logarithmic derivatives, unlike the author's Euler-factor
implementation. The reviewer uses 16 full-prime cores at 106 and 256
at 466, with 2 present; the author uses 8 and 128 odd-prime cores.
Every target core digest and complete prime list is recorded.

For the four small normalization cases, a second calculation enumerates
every full squarefree divisor and multiplies the literal Euler factors.
These checks reproduce -1/6, -1/6, -1/12 and -7/72, respectively.
At both targets the independently recomputed h_n matches the previously
reviewed canonical certificate's squarefree mean. The existing e_n is
read from that same hash-bound certificate, rather than claimed to have
been recomputed by the new signed-mean calculation.

At degree 106 the results are

    f_106 = -19532733987592765141/223243088270288486400,
    e_106 = 28769568774539206967/788792245221685985280,
    e_106+f_106 = -2695050757697894857/52820909278237900800.

Both target degrees satisfy all three strict inequalities

    e_n+f_n < 0,    2e_n+f_n < 0,    h_n+f_n < 0.

The JSON receipt contains the exact fractions at 466 and all three
differences at each target. Thus the proposed universal pointwise
budgets -f_n<=e_n, -f_n<=2e_n and -f_n<=h_n each fail. The necessary
multiplier -f_n/e_n is explicitly computed, without asserting a
universal lower or upper bound on that multiplier.

The elementary primality and interval checks also verify that these
kernels occur in the actual prime-tail identity: (q,p)=(233,127) and
(953,487), respectively. This does not compute e_953, extend the
canonical interval past 512, or prove that a cumulative tail budget
fails. A weighted sum may satisfy an inequality even when these
pointwise comparison proposals fail.

The source's signed-mean negativity question and the unrestricted
canonical positivity problem remain open in this work. Both displayed
f_n are negative, so they do not refute the former. No Lean or official
catalogue acceptance is claimed.
