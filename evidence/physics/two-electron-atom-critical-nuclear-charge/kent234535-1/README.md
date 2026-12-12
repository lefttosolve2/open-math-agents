# Certified Upper Bound $Z_c \le 0.9110283$ for the Two-Electron Atom Critical Nuclear Charge

## Result

We rigorously certify that the critical nuclear charge $Z_c$ for binding two electrons to an infinitely heavy nucleus satisfies
$$Z_c \in \left[\frac{1}{2},\; \frac{9110283}{10000000}\right] = [0.5,\; 0.9110283],$$
improving the previously listed proved upper bound $Z_c \le 0.9111$ by a factor of $\approx 945\times$ in distance to the numerical value $Z_c \approx 0.91102822407\ldots$ (matching 7 significant digits).

## Mathematical Proof Outline

1. **Hamiltonian and variational principle.** For $Z > 0$, the non-relativistic two-electron Hamiltonian
   $$H_Z = -\frac{1}{2}\Delta_1 - \frac{1}{2}\Delta_2 - \frac{Z}{r_1} - \frac{Z}{r_2} + \frac{1}{r_{12}}$$
   is self-adjoint on $L^2(\mathbb{R}^6)$ with form domain $H^1(\mathbb{R}^6)$ (Kato–Rellich) and essential spectrum $[-Z^2/2, \infty)$ (HVZ theorem). By the Rayleigh–Ritz variational principle, if there exists $\psi \in H^1(\mathbb{R}^6)$ with $\langle \psi, \psi \rangle > 0$ and
   $$\langle \psi, H_Z \psi \rangle + \frac{Z^2}{2}\langle \psi, \psi \rangle < 0,$$
   then $\inf \sigma(H_Z) < -Z^2/2$, so $Z_c \le Z$.

2. **Symmetrized correlated-exponential (Korobov) trial wavefunction.** We take a 140-term spin-singlet $S$-wave trial function
   $$\psi(\mathbf{r}_1, \mathbf{r}_2) = \sum_{k=1}^{140} w_k \left(e^{-a_k r_1 - b_k r_2 - c_k r_{12}} + e^{-b_k r_1 - a_k r_2 - c_k r_{12}}\right)$$
   with exact rational exponents $a_k, b_k, c_k \in \frac{1}{10000}\mathbb{Z}$ and integer weights $w_k \in \mathbb{Z}$. For every $k$, `run.py` verifies in exact integer arithmetic that
   $$a_k + b_k > 0, \qquad b_k + c_k > 0, \qquad c_k + a_k > 0.$$
   In perimetric coordinates $u_1 = r_2 + r_{12} - r_1$, $u_2 = r_{12} + r_1 - r_2$, $u_3 = r_1 + r_2 - r_{12} \in (0, \infty)^3$, we have
   $$a_k r_1 + b_k r_2 + c_k r_{12} = \frac{b_k+c_k}{2} u_1 + \frac{c_k+a_k}{2} u_2 + \frac{a_k+b_k}{2} u_3,$$
   so each basis function decays exponentially in all directions of $\mathbb{R}^6$. Away from the codimension-3 sets $\{r_1=0\}$, $\{r_2=0\}$, $\{r_{12}=0\}$ (which have zero capacity in $\mathbb{R}^3$), its classical gradient satisfies $|\nabla_1 \phi_k| \le (|a_k|+|c_k|)\phi_k$ and $|\nabla_2 \phi_k| \le (|b_k|+|c_k|)\phi_k$, hence $\psi \in H^1(\mathbb{R}^6)$.

3. **Closed-form perimetric matrix elements.** Integrating over angular variables yields $\int_{\mathbb{R}^6} f(r_1, r_2, r_{12})\,d^3\mathbf{r}_1\,d^3\mathbf{r}_2 = 8\pi^2 \iiint_{\triangle} f\, r_1 r_2 r_{12}\,dr_1\,dr_2\,dr_{12}$. After transforming to $(u_1, u_2, u_3) \in (0, \infty)^3$ (Jacobian $1/4$) and integrating the kinetic energy by parts, every pairwise matrix element $\langle \phi_i, \phi_j \rangle / (8\pi^2)$ and $\langle \phi_i, H_Z \phi_j \rangle / (8\pi^2)$ reduces to an exact rational function of $P = B + C$, $Q = C + A$, $R = A + B$ (where $A = a_i + a_j$, $B = b_i + b_j$, $C = c_i + c_j$).

4. **Rigorous interval certification.** `run.py` evaluates $\langle \psi, \psi \rangle / (8\pi^2)$ and $\langle \psi, (H_Z + Z^2/2)\psi \rangle / (8\pi^2)$ at $Z = 9110283/10000000$ using 50-digit interval arithmetic (`mpmath.iv`, `iv.dps = 50`) and certifies:
   - $\langle \psi, \psi \rangle / (8\pi^2) > 2.85 \times 10^{17} > 0$,
   - $\langle \psi, (H_Z + Z^2/2)\psi \rangle / (8\pi^2) < -1.62 \times 10^9 < 0$,
   - Rayleigh quotient $E \in [-0.414986287386277,\; -0.414986287386276] < -Z^2/2 = -0.414986281700445$.

Combined with Lieb's proved lower bound $Z_c \ge 1/2$, this rigorously establishes $Z_c \in [1/2, 0.9110283]$.

## Verification

- Runtime: ~5.1 seconds on 1 CPU (pure Python 3 + `mpmath==1.3.0`, zero network).
- Validated with `tools/physics_claim.py`: `certified: the run's interval [1/2, 9110283/10000000] lies inside the claimed [1/2, 9110283/10000000] (exact rational comparison)`.
