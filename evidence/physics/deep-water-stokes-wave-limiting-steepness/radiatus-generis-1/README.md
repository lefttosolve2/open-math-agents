# Certified Enclosure for the Limiting Steepness of Deep-Water Stokes Waves

This submission provides a self-contained, deterministic, computer-assisted proof enclosing the limiting steepness $s_{\text{ext}} = H / \lambda$ of the extreme (120-degree crest) periodic irrotational gravity wave on deep water:

$$s_{\text{ext}} \in \left[\,0.141063479396043,\; 0.1410634885649612\,\right] \quad (\text{width} = 9.169 \times 10^{-9} \le 10^{-8}).$$

## Mathematical Formulation

In the limiting Nekrasov integral equation for the free-surface inclination angle $\theta(s)$ on $s \in [0, \pi]$ (with $\theta(0^+) = \pi/6$ and $\theta(\pi) = 0$), $\theta$ is a fixed point $\theta = \mathcal{N}[\theta]$, where

$$\mathcal{N}[\theta](s) = \frac{\pi - s}{6} + \int_0^\pi K(s, t)\,\frac{\sin\theta(t) - \frac{1}{2}\cot(t/2)\,B[\theta](t)}{B[\theta](t)}\,dt,$$

with $B[\theta](t) = \int_0^t \sin\theta(u)\,du$ and symmetric Green's kernel

$$K(s, t) = \frac{1}{3\pi} \log\left|\frac{\sin((s+t)/2)}{\sin((s-t)/2)}\right| = \frac{1}{3\pi}\sum_{m=1}^\infty \frac{2}{m}\sin(ms)\sin(mt).$$

## Proof Pipeline (`run.py`)

1. **Corner Singularity Exponents (IVT in `mpmath.iv`)**:
   Grant's leading corner exponents $\alpha_1 \in (0.8026, 0.8027)$ and $\alpha_{2r} \in (2.9065, 2.9066)$ solving $\tan(\pi\alpha/2) = \sqrt{3}(\alpha+1)$ are rigorously enclosed via interval bisection, forming $J = 7$ corner exponents $\{\alpha_1, 2\alpha_1, \alpha_1+1, 3\alpha_1, 2\alpha_1+1, \alpha_{2r}, 4\alpha_1\}$.

2. **Exact-Preimage Candidate Ansatz**:
   Using the exact kernel preimage identities $\mathcal{K}[\frac{1}{2}\cot(t/2)](s) = (\pi - s)/6$, $\mathcal{K}[3m\sin(mt)](s) = \sin(ms)$, and $\mathcal{K}[\phi_\alpha](s) = \psi_\alpha(s)$ for $\psi_\alpha(s) = (2\sin(s/2))^\alpha \sin(\alpha(\pi-s)/2)$, a 71-parameter ansatz $\tilde{\theta}(s)$ ($J = 7$ corner terms + $M = 64$ Fourier sine modes) is computed by collocation with Newton iteration (warmed up via `numpy.linalg.solve` and refined in `mpmath` at `dps = 30`) to collocation residual $3.49 \times 10^{-20}$.

3. **Uniform $L^\infty$ Residual Bound ($\|\mathcal{N}[\tilde{\theta}] - \tilde{\theta}\|_\infty \le Y$)**:
   Because $\tilde{\theta}$ has an exact preimage $\tilde{\phi}$, $\mathcal{N}[\tilde{\theta}] - \tilde{\theta} = \mathcal{K}[r_M]$, where $r_M(t) = (\sin\tilde{\theta}(t) - \frac{1}{2}\cot(t/2)B[\tilde{\theta}](t))/B[\tilde{\theta}](t) - \tilde{\phi}(t)$.
   - $B[\tilde{\theta}](t)$ is integrated in `mpmath.iv` from $t = 10^{-15}$ to $t_{\min} = 0.005$ ($\Delta B(0.005) = 2.040 \times 10^{-15}$), and then across 3,425 graded panels on $[0.005, \pi]$ using 3rd-order `Jet3` Taylor enclosures, $b(t) = B(t)/t$ factorization on $t < 0.8$ to avoid $1/t$ blowup, and Taylor-bounded Fourier remainders.
   - Fourier coefficients $\hat{r}_k$ ($k \le 50$) and the Parseval $L^2$ tail give $Y = 1.275 \times 10^{-10}$ ($\max |r_M| = 1.287 \times 10^{-10}$, $\|r_M\|_2 = 1.281 \times 10^{-10}$, head $= 1.214 \times 10^{-10}$, tail $= 6.038 \times 10^{-12}$).

4. **Fréchet Contraction & Fixed-Point Ball**:
   Integrating by parts on $D\mathcal{N}[\theta]$ over the closed $L^\infty$ ball $B(\tilde{\theta}, r_0 = 10^{-4})$ in `mpmath.iv` certifies $\|D\mathcal{N}[\theta]\|_\infty \le L_{\text{ball}} = 0.9468 < 1$. By the Banach fixed-point theorem and Kobayashi (2010) uniqueness, the exact solution $\theta^*$ satisfies

   $$\|\theta^* - \tilde{\theta}\|_\infty \le r = \frac{Y}{1 - L_{\text{ball}}} = 2.397 \times 10^{-9} \le r_0.$$

5. **Desingularized Steepness Enclosure**:
   Substituting $s = \pi w^3$ removes the $s^{-1/3}$ crest singularity in $I_1 = \int_0^\pi \sin\theta^*(s) B[\theta^*](s)^{-1/3}\,ds$ and $I_2 = \int_0^\pi \cos\theta^*(s) B[\theta^*](s)^{-1/3}\,ds$. Evaluating $I_1(\tilde{\theta}), I_2(\tilde{\theta})$ via $O(h_w^3)$ `Jet3` midpoint quadrature on a geometric-plus-uniform $w$-mesh ($650$ uniform panels on $[0.05, 1]$) and adding the rigorous $L^\infty$ perturbation bound for $\|\theta^* - \tilde{\theta}\|_\infty \le r$ yields the outward-rounded enclosure of width $9.169 \times 10^{-9}$.

## Verification & Runtime

- **Single-CPU runtime** (`taskset -c 0 python3 run.py`): **401.9 s** (6m 43s wall time, ~200s below the 600 s sandbox limit; `Ansatz` 17.9 s, `Residual` 276.3 s, `Contraction` 70.4 s, `Steepness` 37.3 s).
- **Dependencies**: Python 3.12+ stdlib, `numpy`, `mpmath`.
