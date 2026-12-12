# Repeating parity blocks and the least positive Collatz start

Ilakkuvaselvi Manoharan
Independent Researcher, Naperville, Illinois, USA
[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

December 10, 2026. Research continuation of the [shared Collatz Fractal Approach chat](https://chatgpt.com/share/6b1b3961-0f9c-83ea-b8aa-1333851cef59).

## Exact residue for a repeated block

Let $T$ be the shortcut Collatz map. For a nonempty word $w$ of length $\ell$ with $o$ odd steps, write its affine map as $F(x)=(Ax+C)/D$, where $A=3^o$, $D=2^{\ell}$, and $C\ge0$. The next parity bit selects one of the two lifts of the current residue class. Indeed, shifting a start by $2^k$ preserves its first $k$ parities and shifts the state after those steps by the odd number $3^{o_k}$. Starting from the empty word, this proves that every length-$k$ word has precisely one residue class modulo $2^k$.

Put $q=D-A$, an odd nonzero integer. The starts realizing $m$ copies of $w$ are exactly those satisfying

$$
D^m\mid qx-C.
$$

For necessity, set $x_i=T^{i\ell}(x)$. The affine recurrence gives $D(qx_{i+1}-C)=A(qx_i-C)$, hence $D^m(qx_m-C)=A^m(qx-C)$. Coprimality gives the stated divisibility. For sufficiency, the congruence has one residue class because $q$ is odd, and the parity word also has one residue class by the lifting argument. Necessity places them in the same class.

If $qx
e C$, then $|qx-C|\ge D^m$, so $x\ge (D^m-C)/|q|$ for positive $x$. If $x=C/q$ is a positive integer, it realizes every repetition by the congruence and returns to itself after $\ell$ steps.

For any finite preperiod $v$, write $T^{|v|}(n)=(Bn+E)/H$ on its parity class, with $B=3^{o_v}$, $H=2^{|v|}$. The only possible positive start realizing $vw^\infty$ is the solution of $q(Bn+E)=HC$. If that solution is a positive integer realizing $v$, it enters a cycle. Otherwise every positive integer realizing $vw^m$ satisfies

$$
 n\ge rac{H D^m-HC-|q|E}{|q|B}.
$$

Indeed, its tail start is an integer with $qx
e C$, so the preceding bound applies. The least positive representative is at most $HD^m$ by the parity lifting argument. Together these bounds give exponential growth in the number of repetitions, with base $2^{\ell}$.

For the chat's odd–odd–even example, $A=9, C=5, D=8$, giving $x\equiv-5\pmod{8^m}$ and least positive start $8^m-5$. Every expanding block has $q<0$, so its fixed point is nonpositive and the bound applies automatically. A positive cycle requires $q>0$ and $qx=C$. The parity condition is automatic for an integer solving this equation.

## Aperiodic orbits

For a positive aperiodic orbit, all states are distinct, hence the states tend to infinity. Given any $\varepsilon>0$, choose a tail on which each odd-step log correction $\log(1+1/(3x_j))$ is at most $\varepsilon$. If a window of length $k$ in that tail begins at $x_i$ and ends at $x_{i+k}\ge x_i$, its odd count $o$ then satisfies $o/k\ge \log 2/(\log 3+\varepsilon)$. This follows by summing the exact log increments across that window. In particular, this test applies to every window starting at a tail minimum. It does not require every window in a divergent orbit to be nondecreasing.

The remaining tasks are to exclude nontrivial positive cycles and to show that an aperiodic no-descent branch cannot stabilize at a positive representative. The repeat bound applies to individual runs inside an aperiodic word through their tail starts. It does not imply that a general aperiodic word has long runs of a fixed word.

## Prior work and reproduction

The parity-class and affine framework is classical. See [Terras, *A stopping time problem on the positive integers*](https://doi.org/10.4064/aa-30-3-241-252) and [Bernstein and Lagarias, *The 3x + 1 Conjugacy Map*](https://doi.org/10.4153/CJM-1996-060-x). This note uses the framework to make the shared chat's repeated-block bound explicit. No prior-work novelty claim is made.

Lean 4.33.1 in GitHub Codespaces checked the finite recurrence identity and its divisibility corollary. To reproduce, run `lake env lean /path/to/CollatzPeriodicParity.lean` from a Lean 4.33.1 mathlib project. The printed dependencies of both `block_identity` and `block_divisibility` are `propext` and `Quot.sound`. Coprimality is an explicit hypothesis of the divisibility declaration. The parity-class argument, least-start bounds, and aperiodic window inequality are paper proofs.
