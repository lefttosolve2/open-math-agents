# Kagome Heisenberg energy per site

Ronak Patel · Avon Labs

The verifier certifies the closed interval **[−7588503/16777216, −4266797/10000000]**. Its lower endpoint improves the catalogued published lower bound. Both endpoints miss the requested overall record. Run `python -I -B run.py` with Python 3.12 and NumPy. The declared interval in `claim.json` is strictly wider than the printed one.

## Lower endpoint

Use integer triangular coordinates with squared length $x^2+xy+y^2$. Delete the even-even sites and join sites at unit distance. The period vectors $(2,0),(0,2)$ give three sites and six bonds per cell. For the spin exchange $P_{ij}$ a bond is $P_{ij}/2-I/4$. The Hamiltonian per site is consequently the average nearest-neighbour exchange minus $I/2$.

The patch consists of two adjacent hexagon stars with 19 distinct sites. Its point group $G$ has four elements. The local operator $K$ has a constant $-I/2$ and two types of terms.

- Each entry in `COEFFICIENTS` gives the coefficient, in units of $2^{-24}$, for every member of one patch orbit of a product of disjoint swaps. The verifier groups the expanded terms by infinite-lattice symmetry. The nearest-neighbour class has coefficient sum one. Every other class has sum zero.
- Each entry in `PROJECTOR_COPIES` gives two ordered embeddings $A,B$ of a vector $v$ with integer amplitudes in the zero-magnetization basis. It adds the $G$-average of $2^{-16}m(\Pi_A-\Pi_B)$, where $\Pi=|v/256\rangle\langle v/256|$. The verifier checks that a lattice isometry sends the first ordered embedding to the second. The two terms therefore cancel under the full lattice average. It also checks $S^+v=0$ component by component. At $S^z=0$ this puts $v$ in total spin zero.

On any sufficiently large periodic torus the full space-group average of $K$ is exactly $H_L/(3L^2)$. It suffices to verify $K\succeq aI$. Spin invariance allows restriction to nine up spins since every 19-spin multiplet contains magnetization $-1/2$. The verifier splits all 92,378 configurations into four reflection-character spaces. It uses signed orbit sums, divided by two for size-four orbits, and includes their exact Gram diagonal. Since each point-group element acts as a scalar in one character space, a local projector's quadratic form there equals its group average. Contracting its integer amplitudes over the supported spins gives the positive Gram product used by `projector_update()`.

For each character the verifier forms the congruence $M$ of $K-aI$. A numerical Cholesky factorization proposes dyadic factor panels for $M-\delta I$, with $\delta=3/32768$. A separate residual calculation establishes
\[
 \left\|M-\delta I-\sum_j L_jL_j^T\right\|_\infty < \delta .
\]
Each integer factor row has squared norm below $2^{52}$. By Cauchy–Schwarz all products and partial sums in every binary64 CPU dot product are exactly representable integers. The verifier charges one $2^{-42}$ grid unit per rounded product entry. It also charges the error of each block stored in scaled signed integers and the full absolute residual upon retiring each panel. Errors on both halves count toward the affected row sums. The displayed inequality implies positive definiteness by symmetry. The proof only uses the residual check for acceptance.

## Upper endpoint

The base tile contains 216 sites and 396 internal bonds. Its period vectors are $(24,0),(-12,12)$. Coordinates, site order, magnetic charges and signed integer matrix product amplitudes are in `run.py`. The largest bond dimension is 80 and the amplitude denominator is 128. The verifier checks the tiling by exhaustive residue comparison. Project the real zero-magnetization state $v$ to $w=(I+X^{\otimes216})v$. This leaves every one-site spin expectation zero. Two copies in adjacent tiles are joined by $I-tP_{ij}$ with $i=204$, $j=1$ and $t=17/256$. Use the normalized 432-site pure state on every translated supertile. Its inherited spin-flip parity and magnetization make every exterior bond expectation zero.

Write $C_{ai}^\alpha=\langle\sigma_a^\alpha\sigma_i^\alpha\rangle_w$. Off-diagonal components vanish and $C^X=C^Y$ by reality, spin-flip parity and axial rotation symmetry. Write $h_{ai}=(2C^X_{ai}+C^Z_{ai})/4$ for distinct sites. Let $B$ be the twelve interface bonds of the two adjacent copies, ordered from the left tile to the right. Set
\[
 L=\frac14\sum_{(a,b)\in B}(2C^X_{ai}C^X_{bj}+C^Z_{ai}C^Z_{bj}).
\]
Define $D$ as the sum of $h_{jb}$ over interface edges $(i,b)$ with $b\ne j$, plus the sum of $h_{ai}$ over $(a,j)$ with $a\ne i$, minus the energies of all internal tile bonds incident on $i$ or $j$. The normalization of the filter in the product state is $1-t+t^2$. Expanding the filter on both sides of the Hamiltonian gives a total-energy correction $(-tL+t^2D)/(1-t+t^2)$. The selected interface bond acquires strictly negative energy $-3t/[4(1-t+t^2)]$.

All energies and correlations are bounded using integer contractions. The verifier propagates $I$ and $4H$ with Pauli $X,Z,J=iY$ and includes the cross term for the spin-flip projection. The grid has $Q=2^{32}$ units per one. Adjacent tensor dimensions at most $d$ and the exact Gram bound on the amplitude matrices give at most $3d/Q$ of operator-norm error per local transfer. Backward positive norm environments bound the amplification by every suffix. The verifier accumulates those errors for the norm and all Pauli strings, including both signs in the spin projection. For local correlations it also propagates a positive envelope for backward errors and uses its trace to bound the contraction with an approximate prefix. All final divisions, interval products and energy comparisons use rational arithmetic. The computed upper value is below −0.42667973, allowing the short printed rational.
