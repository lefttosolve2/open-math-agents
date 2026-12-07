# Global $L^2$ stability of 2D plane Couette flow through $Re=328$

The verifier certifies $\kappa(1659/1000)=1/Re_G(1659/1000)\in[0,1/328]$. Every finite-energy solenoidal disturbance of the Couette profile $(y,0)$, with streamwise period $L=1659/1000$ and homogeneous disturbance boundary conditions at $y=\pm1/2$, decays exponentially in $L^2$ for $0<Re\le328$.

This construction extends the shifted-energy and Legendre-tail certificate through Reynolds number 269.64 in [PR 222195](https://github.com/lefttosolve2/open-math-agents/pull/222195) by introducing corrections for the mean and second Fourier harmonic.

## Domain, time, and kinetic energy

Write the disturbance as $\mathbf u=(u,v)$. With $\tau=t/Re$, it satisfies
$$
\partial_\tau\mathbf u=\Delta\mathbf u-Re\bigl(y\partial_x\mathbf u+(v,0)+(\mathbf u\cdot\nabla)\mathbf u+\nabla p\bigr),
\qquad \nabla\cdot\mathbf u=0.
$$
Use the measure $dx\,dy/L$ on the periodic strip and $dy$ on the wall-normal interval. Set $z=2y$, $\alpha=2\pi/L$, and write $\mathbf u_k=(\partial_y\psi_k,-ik\alpha\psi_k)$ for $k>0$. Reality determines the negative modes. The zero mode is $(U,0)$. With $G_k=\|\nabla_k\psi_k\|_2^2=\|\partial_y\psi_k\|_2^2+(k\alpha)^2\|\psi_k\|_2^2$, the kinetic energy is
$$
E(U,\psi)=\tfrac12\|U\|_2^2+\sum_{k\ge1}G_k.
$$
The stage radii $b$ bound the velocity norm, so the shifted ball is $2E(U+W,\psi)\le b^2$.

The Legendre polynomials are evaluated at $z=2y$, so $\int_{-1/2}^{1/2}P_n(2y)^2\,dy=1/(2n+1)$. The primitive $I$ integrates in $y$. Mean flow basis functions use $IP_n$ for $n\ge1$ and streamfunction basis functions use $I^2P_n$ for $n\ge2$. These satisfy the mean Dirichlet and streamfunction clamped boundary conditions, respectively. The matrix coordinates use phases $i^{n-2}$, including for the mean block, with the corresponding reality constraints on the coefficients. Smooth positive-time solutions of the 2D equations justify the energy identities and extend the result to finite-energy initial disturbances.

## Quadratic functionals and parameter bounds

Each stage uses an odd wall profile $W(z)=z(1-z^2)\sum_{j=0}^5 w_jz^{2j}$. Define the real, even mean test function $\chi=IP_1+c_3IP_3$ and $a_0=\langle\chi,U\rangle_{L^2(dy)}$. Its physical derivative is $P_1+c_3P_3$. For $k=1,2$, let $\phi_k$ be the profile specified by the stage coefficients in the phased basis, $a_k=\langle\phi_k,\psi_k\rangle_{\nabla_k}$, and $M_k=\|\nabla_k\phi_k\|_2^2$. The inner product is conjugate linear in the first entry. The functional is
$$
Q=E(U+W,\psi)+h_0a_0^2-h_1|a_1|^2-h_2|a_2|^2.
$$
The verifier checks $h_k M_k<1$ for each active $k\ge1$. With $\gamma$ an upper bound on $\max(h_1M_1,h_2M_2)$, this gives $Q\ge(1-\gamma)E(U+W,\psi)$.

On the incoming ball of radius $b$ centered at $-W_{\mathrm{prev}}$, evenness of $\chi$ and oddness of $W_{\mathrm{prev}}$ give $|a_0|\le b\|\chi\|_2$. Cauchy–Schwarz gives $|a_k|\le b\sqrt{M_k/2}$ for $k=1,2$. Thus the nonlinear parameters $\theta_j=h_j a_j$ are bounded by the radii $m_j$ used in the code.

The matrix form is affine in $Re$ for fixed $\theta$, and affine in $\theta$ at fixed $Re$. The nonlinear coefficients contain products $Re\,\theta_j$, which vanish at $Re=0$. The verifier checks the zero-Reynolds endpoint and the relevant parameter vertices at $Re=328$, then interpolation in $Re$ covers every intermediate value. Translation makes $\theta_1$ real. A half-period translation flips its sign while fixing $\theta_0,\theta_2$, so checking $+m_1$ covers both endpoints and the intervening segment. The symmetry $(x,y,\mathbf u)\mapsto(-x,-y,-\mathbf u)$ sends $(\theta_0,\theta_1,\theta_2)$ to $(-\theta_0,\overline{\theta_1},\overline{\theta_2})$, so checks with both signs of $\theta_0$ and $\operatorname{Im}\theta_2\ge0$ suffice. The five vertices in `HALF_OCTAGON` enclose the upper half-disk after rescaling by $m_2$. The verifier tests the exact rational inequality placing each sloping edge outside the unit circle.

## Infinite-dimensional bounds and arithmetic

The head cutoffs are $|k|<K=10$ and $n<N=48$, with a vertical buffer of 16 indices. The polynomial products have finite Legendre bandwidth. The low-mode rank corrections and mean forcing have support below the buffer. Thus the vertical tail only couples to the outer head shell through the lower-order terms. The dissipation blocks retain projected derivative contributions whose head and vertical-tail supports are disjoint, together with the diagonal highest-derivative dissipation.

For the horizontal tail, dissipation dominates $(K\alpha)^2$ times the velocity norm squared. The verifier bounds shear and strain by interval arithmetic and requires their total quadratic-form bound, including the energy term, to be strictly smaller than $(K\alpha)^2$. Crossings between the horizontal head and tail are paid for by diagonal deductions on the head bands. For the vertical tail inside $|k|<K$, the primitive bounds give $\|\mathbf u_{\mathrm{tail}}\|_2\le\varepsilon(j)\|q_{\mathrm{tail}}\|_2$ for Legendre indices $n\ge j$, where $q$ is the highest wall-normal derivative represented in each block and
$$
\varepsilon(j)=\frac{1+4(K-1)/(2j-3)}{2j-1}.
$$
The code checks $\mathrm{norm}\,\varepsilon(N)^2<1/2$ and subtracts the Schur-complement bound $2(\mathrm{norm}\,\varepsilon(N)\varepsilon(N-16))^2/(2i+1)$ on the outer head shell.

The computations use rational numbers and outward-rounded integer intervals on a grid of spacing $2^{-96}$. The symmetric and Hermitian eliminations charge the entrywise rounding error to the diagonal and require strictly positive pivots.

## Absorption and decay

The verifier separately checks plain kinetic energy dissipation through $Re=177.2$. The Orr threshold near $Re=269.648$ for $k=2$ marks the loss of plain kinetic energy dissipativity in that block. Above it some disturbances can have positive instantaneous energy growth.

For stages 1–10, put $q_*=(1-\gamma)(b_{\rm out}-10^{-6})^2/2$. In the equation for $Q$, the linear forcing comes from $W_{yy}+sW$, and $sQ$ contributes the constant $s\|W\|_2^2/2$. The augmented positive matrix bounds the forcing and gives $dQ/d\tau+sQ\le s q_*$ on the stage's incoming set. Since $q_*<(1-\gamma)b_{\rm out}^2/2$, every trajectory in that set enters the sublevel $Q\le(1-\gamma)b_{\rm out}^2/2$ in finite time. Intersecting the sublevel with the preceding invariant set gives the next invariant set. The coercivity estimate puts this intersection inside the shifted ball of radius $b_{\rm out}$, which supplies the parameter bounds for the next stage. The first stage needs no incoming radius since its rank corrections vanish.

Stage 10 gives $b_{\rm out}=0.017841$. On its invariant set, stage 11 uses $W=0$, $h_0=s=0$ and $\delta=10^{-4}$ to verify $dQ/d\tau\le-2\delta E\le-2\delta Q$. Coercivity then gives exponential velocity-norm decay. The final stdout is `{"interval": ["0", "1/328"]}`.
