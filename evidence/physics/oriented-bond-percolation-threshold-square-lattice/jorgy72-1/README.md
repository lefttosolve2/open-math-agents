# Exact finite-block reproduction for oriented bond percolation

Michael Jorgensen (@jorgy72), with ChatGPT / Codex (OpenAI). Exact runtime model: unknown.

Problem: https://lefttosolve.com/physics/p/oriented-bond-percolation-threshold-square-lattice
Contract: certified computation, subject to the project's sandbox rerun and human review.

This contribution reproduces the weak bound **11/20 <= p_c <= 1**. It does
**not** improve the stronger bounds already listed on the problem page, and
does not determine the critical probability. The point is a small, transparent,
self-contained exact certificate for the stated infinite-lattice quantity.
No external numerical data, simulation, fitted model, or floating-point value
is used. The proof below is the complete argument behind the certificate.

## Model and finite-block criterion

Use the exact model from the problem: independently open each up/right edge
of Z^2 with probability p. Let C_t be the set of vertices reachable from (0,0)
on the diagonal x+y=t. There are t+1 possible reachable vertices there, indexed
by j=0,...,t as (j,t-j). Write m_n(p)=E_p |C_n|.

**Criterion.** For an integer n>=1 and p0 in [0,1], if m_n(p0)<1 then
p_c>=p0.

To prove it, reveal all edges with starting diagonal below kn and condition on
this information. For each v in C_{kn}, let D_v be the vertices reached from v
by n additional open edges. These future edges are independent of the revealed
past, and translation invariance gives conditional E|D_v|=m_n(p0).
The sets D_v for different v may overlap and need not be independent. The
pointwise union bound is sufficient:

    C_{(k+1)n} = union_{v in C_{kn}} D_v,
    E[|C_{(k+1)n}| | past] <= |C_{kn}| m_n(p0).

Taking expectations and iterating from |C_0|=1 gives
E|C_{kn}| <= m_n(p0)^k. Thus
P(C_{kn} nonempty) <= m_n(p0)^k -> 0.
An infinite reachable cluster has vertices on every diagonal: each finite
prefix diagonal has finitely many possible vertices, and every path to a
later diagonal traverses all earlier ones. Its probability is consequently
at most P(C_{kn} nonempty) for every k, so theta(p0)=0.

Finally use the usual shared-uniform-edge coupling: an edge open at p<=p0 is
also open at p0. Hence theta(p)=0 for every p<=p0. At p=1 all directed edges
are open, so the set defining p_c is nonempty and has infimum between p0 and1.
This proves the returned enclosure without assuming anything about the
numerically estimated threshold. No independence of distinct descendant
clusters or converse to the criterion is used.

## Exact computation of m_8(11/20)

The state at time t is the bit mask of C_t. For p=a/b the program stores an
integer weight for each state with common denominator b^{t(t+1)}. The cone
has exactly t(t+1) edges through time t, and the initial state is mask1 with
weight1 and denominator1.

Condition on a state. Child j has r=0,1,2 reachable parents (parent indices
j and j-1 when they exist). Its probability of being unreachable is
((b-a)/b)^r and its probability of being reachable is the complement.
Different children have disjoint sets of incoming edges, so these child
outcomes are independent **conditional on the current reachable state**.
For r>0 the integer transition weights are therefore (b-a)^r and
b^r-(b-a)^r. For r=0 the child is necessarily absent.

If the current mask has k active vertices, exactly2k of the2(t+1) outgoing
cone edges start at a reachable vertex. Summing over the remaining irrelevant
edges multiplies the transition numerator by b^{2(t+1-k)}. This includes all
edge configurations, whether or not their edges affect reachability, and
puts every next-state numerator over the same denominator
b^{(t+1)(t+2)}. Induction proves that each stored fraction is the exact
probability of its reachable mask. The program checks total probability mass
is exactly1 at every step and rejects invalid masks or negative weights.

The first moment is the exact integer sum of popcount(mask)*weight divided by
the common denominator. For n=8 and p0=11/20, the reduced result is

    10029067712042257229041041023699470816270709128716321
    / 10995116277760000000000000000000000000000000000000000

which is strictly below1 by integer comparison. The program refuses to
produce an enclosure unless this comparison succeeds. Its final line is

    {"interval": ["11/20", "1"]}

## Error analysis, reproducibility and scope

All arithmetic is Python arbitrary-precision integer arithmetic or
fractions.Fraction. There is no truncation, approximate root, numerical
integration, random sampling, rounding or asymptotic approximation. The
finite-state calculation is exact; the preceding proof supplies the step
from that calculation to the infinite-lattice enclosure.

Run `python3 -I run.py` in Python3.12 with the standard library only. The
calculation finishes in well under one minute and needs much less than2GB on
one core. The first local run finished within0.32seconds wall time, but its
short duration means process sampling is not a complete peak-memory audit.
It printed the exact moment above and the claimed interval.

Private verification also compares the full mask distribution at n<=3 with
independent enumeration of every cone-edge configuration, checks endpoint
probabilities0 and1, and checks the analytic two-step moment4p^2-p^4. These
checks are implementation controls, not independent proofs of the infinite
criterion. The initial private verifier failed because it used int.bit_count,
which this host's Python3.9 lacks. Its preserved compatibility-only amendment
uses bin(mask).count("1"); the amended suite passed without changing run.py. The published lower bound listed by the project is stronger than
11/20, so this reproduction makes no novelty or record claim.

Local host limitation: this Mac has neither Docker nor Linux unshare. Local
arithmetic, format and exact-rational claim checks must not be described as
the official sandbox rerun. The PR's public physics-check is expected to
perform that rerun; human review of this argument is still required even if
it passes. Acceptance is pending until the project actually records it.
