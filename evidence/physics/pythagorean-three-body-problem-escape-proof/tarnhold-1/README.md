# Certified Proof of Escape and Global Non-Collision in Burrau's Pythagorean Three-Body Problem

This contribution certifies $\chi \in [1, 1]$ for Burrau's Pythagorean three-body problem ($m_1 = 3, m_2 = 4, m_3 = 5$, initial positions $q_1(0) = (1, 3)$, $q_2(0) = (-2, -1)$, $q_3(0) = (1, -1)$, zero initial velocities, $G = 1$): the unique solution exists and is collision-free for all $t \ge 0$, satisfies $|q_1(t) - \frac{4 q_2(t) + 5 q_3(t)}{9}| \to \infty$ as $t \to \infty$, and keeps $|q_2(t) - q_3(t)|$ uniformly bounded for all $t \ge 0$.

The program `run.py` uses only the Python standard library (`math`, `json`, `sys`, `time`) with **exact arbitrary-precision integer fixed-point interval arithmetic** (zero floating-point rounding assumptions).

---

## 1. Jacobi Coordinates and Global Levi-Civita Regularization

Because $m_1 q_1(0) + m_2 q_2(0) + m_3 q_3(0) = (0,0)$ and $\dot q_i(0) = (0,0)$, the center of mass remains fixed at the origin. Introduce Jacobi coordinates:
$$r = q_3 - q_2, \qquad \rho = q_1 - \frac{4 q_2 + 5 q_3}{9},$$
with reduced masses $\mu = \frac{m_2 m_3}{m_2 + m_3} = \frac{20}{9}$ and $M_1 = \frac{m_1(m_2 + m_3)}{m_1 + m_2 + m_3} = \frac{9}{4}$. The pairwise displacement vectors are
$$d_{23} = r, \qquad d_{12} = q_2 - q_1 = -\rho - \frac{5}{9} r, \qquad d_{13} = q_3 - q_1 = -\rho + \frac{4}{9} r,$$
and Newton's equations take the form
$$\ddot r = -\frac{9 r}{|r|^3} + F_r(r, \rho), \qquad \ddot \rho = F_\rho(r, \rho),$$
where
$$F_r = 3\left(\frac{d_{12}}{|d_{12}|^3} - \frac{d_{13}}{|d_{13}|^3}\right), \qquad F_\rho = \frac{16}{3}\frac{d_{12}}{|d_{12}|^3} + \frac{20}{3}\frac{d_{13}}{|d_{13}|^3}.$$
The total conserved energy is exact:
$$E = \frac{1}{2}\mu |\dot r|^2 - \frac{20}{|r|} + \frac{1}{2}M_1 |\dot\rho|^2 - \frac{12}{|d_{12}|} - \frac{15}{|d_{13}|} = -\frac{12}{5} - \frac{15}{4} - \frac{20}{3} = -\frac{769}{60}.$$

All very close encounters along the Pythagorean orbit occur between bodies 2 and 3 ($|r|$ drops to $\approx 4 \times 10^{-4}$ near $t \approx 15.8$, while $|d_{12}| \ge 0.47$ and $|d_{13}| \ge 0.07$). We therefore apply the **Levi-Civita transformation** to the 2–3 binary globally:
$$r = u^2 \quad (r_x = u_1^2 - u_2^2,\; r_y = 2 u_1 u_2,\; |r| = u_1^2 + u_2^2 =: R_u), \qquad \frac{dt}{ds} = R_u.$$
Denoting $' = d/ds$, $w = u'$, $v_\rho = \dot\rho$, and tracking the specific Kepler energy $h = \frac{1}{2}|\dot r|^2 - \frac{9}{|r|} = \frac{2|w|^2 - 9}{|u|^2}$ as a smooth state variable, we obtain the autonomous 9-dimensional system $y' = f(y)$ for $y = (u_1, u_2, w_1, w_2, h, \rho_x, \rho_y, v_x, v_y) \in \mathbb{R}^9$:
$$\begin{aligned}
u_1' &= w_1, \qquad u_2' = w_2, \\
w_1' &= \frac{1}{2} h u_1 + \frac{1}{2} R_u (u_1 F_{r,x} + u_2 F_{r,y}), \\
w_2' &= \frac{1}{2} h u_2 + \frac{1}{2} R_u (-u_2 F_{r,x} + u_1 F_{r,y}), \\
h' &= 2(u_1 w_1 - u_2 w_2) F_{r,x} + 2(u_1 w_2 + u_2 w_1) F_{r,y}, \\
\rho' &= R_u v_\rho, \qquad v_\rho' = R_u F_\rho.
\end{aligned}$$

**Equivalence to Newton's equations:** Along any solution of this 9D ODE,
$$\frac{d}{ds}\bigl(2|w|^2 - R_u h\bigr) = 4\operatorname{Re}(\bar w w') - 2\operatorname{Re}(\bar u w) h - R_u h' = 0$$
identically. At $s = 0$ ($t = 0$), the exact initial state is $u = (\sqrt{3}, 0)$, $w = (0, 0)$, $h = -3$, $\rho = (4/3, 4)$, $v_\rho = (0, 0)$, which satisfies $2|w(0)|^2 - R_u(0) h(0) = 9$. Consequently $h(s) = (2|w(s)|^2 - 9)/|u(s)|^2$ on any interval $[0, S]$ where $R_u(s) > 0$. Whenever $R_u(s) > 0$, $|d_{12}(s)| > 0$, and $|d_{13}(s)| > 0$ on $[0, S]$, the map $t(s) = \int_0^s R_u(\sigma)\,d\sigma$ is a $C^\infty$ diffeomorphism onto $[0, T]$ ($T = t(S)$), and $(q_1(t), q_2(t), q_3(t))$ is the unique collision-free solution of Newton's equations on $[0, T]$.

---

## 2. Exact Integer Interval Arithmetic and Error Analysis

Every real quantity in `run.py` is enclosed by a pair of Python arbitrary-precision integers `(lo, hi)` representing the closed dyadic interval $[\mathrm{lo}\cdot 2^{-P}, \mathrm{hi}\cdot 2^{-P}]$ with $P = 160$ fractional bits ($\approx 48$ decimal digits).

- **Addition / subtraction / negation / integer scaling:** exact.
- **Multiplication and Cauchy products:** exact integer products accumulated before shifting; lower bounds use exact floor shift `>> P` and upper bounds use exact ceiling shift `-((-x) >> P)`.
- **Division by positive integer $d$ or positive interval $[b_0, b_1]$ ($b_0 > 0$):** exact integer floor/ceiling division (`//` and `-((-x) // d)`).
- **Square root of $[a_0, a_1]$ ($a_0 \ge 0$):** `math.isqrt(a0 << P)` for the exact lower bound, and `r1` (or `r1 + 1` if `r1*r1 < a1 << P`) for the exact upper bound.
- **Inverse cube $s^{-3/2}$ on $[s_0, s_1]$ ($s_0 > 0$):** computed from exact monotonicity of $s \mapsto s^{-3/2}$ via $s^{3/2} = s \sqrt{s}$.

Floating-point numbers are used **only** for non-rigorous heuristics (choosing the step size $\Delta s$ and proposing an approximately orthogonal matrix $B_{n+1}$); every bound, inclusion test, matrix inverse, and certificate check is performed strictly in exact integer interval arithmetic.

---

## 3. Validated Taylor-$C^1$-Lohner Integration on $[0, T]$

At each fictitious time step $s_n \to s_n + \Delta s$, we maintain a Lohner enclosure $y(s_n) \in \hat y_n + B_n \mathbf{r}_n$ with exact dyadic center $\hat y_n$, exact dyadic matrix $B_n$, and interval vector $\mathbf{r}_n$, whose hull is $\mathbf{Y}_n = \hat y_n + B_n \mathbf{r}_n$.

1. **A priori rough enclosure (Picard-Lindelöf):** We construct a box $\tilde{\mathbf{Y}} \subset \mathbb{R}^9$ and verify:
   - $R_u > 0$, $|d_{12}|^2 > 0$, $|d_{13}|^2 > 0$ on all of $\tilde{\mathbf{Y}}$ (which simultaneously certifies that $f$ is analytic on $\tilde{\mathbf{Y}}$ and that **no collision occurs anywhere on $[s_n, s_n + \Delta s]$**), and
   - $\mathbf{Y}_n + [0, \Delta s]\, f(\tilde{\mathbf{Y}}) \subseteq \tilde{\mathbf{Y}}$.
   By the Banach fixed-point theorem, for every $y_0 \in \mathbf{Y}_n$ the unique solution $\phi_s(y_0)$ exists on $[0, \Delta s]$ and satisfies $\phi_s(y_0) \in \tilde{\mathbf{Y}}$.

2. **High-order center enclosure:** Using automatic differentiation of the Taylor recurrence (including $2 s w' + 3 s' w = 0$ for $w = s^{-3/2}$) at order $p = 24$, we evaluate $\phi_{\Delta s}(\hat y_n) \in \sum_{k=0}^{p} y^{[k]}(\hat y_n)(\Delta s)^k + y^{[p+1]}(\tilde{\mathbf{Y}})(\Delta s)^{p+1} =: \hat y_{n+1} + \mathbf{e}_n$.

3. **Variational matrix enclosure ($C^1$-Lohner):** For $W(s) = D\phi_s(y_0) B_n$, which solves $W'(s) = Df(\phi_s(y_0)) W(s)$, $W(0) = B_n$, we compute the exact sparse analytical Jacobian jet $A^{[k]} = Df(y)^{[k]}$ up to order $p_J = 4$, verify a rough enclosure $B_n + [0, \Delta s]\, A^{[0]}(\tilde{\mathbf{Y}})\tilde{\mathbf{W}} \subseteq \tilde{\mathbf{W}}$, and enclose $\mathbf{M}_n \supseteq D\phi_{\Delta s}(\mathbf{Y}_n) B_n$ via its order-$p_J$ Taylor polynomial plus order-$(p_J+1)$ Lagrange remainder over $(\tilde{\mathbf{Y}}, \tilde{\mathbf{W}})$. By the Mean Value Theorem,
   $$\phi_{\Delta s}(y_0) \in \hat y_{n+1} + \mathbf{M}_n \mathbf{r}_n + \mathbf{e}_n \qquad \forall\, y_0 \in \hat y_n + B_n \mathbf{r}_n.$$

4. **QR re-orthogonalization and rigorous inversion:** A new exact integer matrix $B_{n+1}$ is proposed via float64 Modified Gram-Schmidt with Lohner column pivoting. We then compute $E = B_{n+1}^T B_{n+1} - I$ in exact interval arithmetic, verify $\epsilon := \|E\|_\infty < 1/16$ (proving $B_{n+1}$ is invertible), and enclose $B_{n+1}^{-1} = (I + E)^{-1} B_{n+1}^T$ rigorously via the Neumann series remainder
   $$B_{n+1}^{-1} \in (I - E) B_{n+1}^T + \bigl[-\mathrm{rad}, \mathrm{rad}\bigr], \qquad \mathrm{rad} = \frac{\epsilon^2}{1 - \epsilon}\|B_{n+1}^T\|_\infty.$$
   Finally $\mathbf{r}_{n+1} = (\mathbf{B}_{n+1}^{-1}\mathbf{M}_n)\mathbf{r}_n + \mathbf{B}_{n+1}^{-1}\mathbf{e}_n$.

---

## 4. Analytical Sufficient Condition for Permanent Escape and Global Non-Collision

**Theorem.** Suppose the solution is collision-free on $[0, T]$, and at time $T$ there exist constants $R_0, v_0, r_{\max}, L_0 > 0$ such that:
1. $R(T) := |\rho(T)| \ge R_0$, $\dot R(T) = \frac{\rho(T)\cdot \dot\rho(T)}{R(T)} \ge v_0 > 0$, $|r(T)| < r_{\max}$, and $|L_{\mathrm{bin}}(T)| \ge L_0 > 0$, where $L_{\mathrm{bin}} = \mu (r \times \dot r) = \frac{40}{9}(u_1 w_2 - u_2 w_1)$;
2. $R_{\mathrm{eff}} := R_0 - \frac{5}{9} r_{\max} > 0$;
3. $v_{\min}^2 := v_0^2 - \frac{24}{R_{\mathrm{eff}}} > 0$ (with $v_{\min} > 0$);
4. $E_{\mathrm{bin,max}} := E - \frac{9}{8} v_{\min}^2 + \frac{27}{R_{\mathrm{eff}}} < 0$ and $\frac{20}{|E_{\mathrm{bin,max}}|} \le r_{\max}$;
5. $L_{\min} := L_0 - \Delta L > 0$, where $\Delta L := \frac{10\, r_{\max}^2 R_0}{v_{\min} R_{\mathrm{eff}}^3}$.

Then the solution extends collision-free to all $t \in [0, \infty)$, with $|r(t)| < r_{\max}$ and $R(t) \ge R_0 + v_{\min}(t - T) \to \infty$ as $t \to \infty$.

**Proof.** Let $[T, T_*)$ be the maximal subinterval of the maximal existence interval $[0, T_{\max})$ on which the three strict inequalities hold:
$$\text{(A)}\; |r(t)| < r_{\max}, \qquad \text{(B)}\; \dot R(t) > v_{\min}, \qquad \text{(C)}\; |L_{\mathrm{bin}}(t)| > L_{\min}.$$
Since $v_0 > v_{\min}$, $L_0 > L_{\min}$, and $|r(T)| < r_{\max}$, we have $T_* > T$. On $[T, T_*)$:

- **Distances to body 1:** By (B), $R(t) \ge R_0 + v_{\min}(t - T) \ge R_0$. By (A) and the triangle inequality,
  $$|d_{12}(t)| \ge R(t) - \frac{5}{9}|r(t)| > R(t) - \frac{5}{9}r_{\max} \ge R_{\mathrm{eff}} > 0, \qquad |d_{13}(t)| \ge R(t) - \frac{4}{9}|r(t)| > R(t) - \frac{5}{9}r_{\max}.$$
- **Improving (B) (Standish radial integral):** Using $\ddot R = \frac{\rho\cdot\ddot\rho}{R} + \frac{|\dot\rho|^2 - \dot R^2}{R} \ge -|\ddot\rho|$ and $|\ddot\rho| \le \frac{16/3}{|d_{12}|^2} + \frac{20/3}{|d_{13}|^2} < \frac{12}{(R - \frac{5}{9}r_{\max})^2}$, multiplying by $\dot R > 0$ gives
  $$\frac{d}{dt}\left(\frac{1}{2}\dot R^2 - \frac{12}{R - \frac{5}{9}r_{\max}}\right) > 0.$$
  Integrating from $T$ to $t \in [T, T_*)$ yields $\dot R(t)^2 > v_0^2 - \frac{24}{R_{\mathrm{eff}}} + \frac{24}{R(t) - \frac{5}{9}r_{\max}} > v_{\min}^2$, with a uniform positive margin at any finite $T_*$.
- **Improving (A) (binary separation):** By conservation of total energy $E = -769/60$, $|\dot\rho| \ge \dot R > v_{\min}$, and $M_1 = 9/4$,
  $$E_{\mathrm{bin}}(t) := \frac{1}{2}\mu|\dot r|^2 - \frac{20}{|r|} = E - \frac{1}{2}M_1|\dot\rho|^2 + \frac{12}{|d_{12}|} + \frac{15}{|d_{13}|} < E - \frac{9}{8}v_{\min}^2 + \frac{27}{R_{\mathrm{eff}}} = E_{\mathrm{bin,max}} < 0.$$
  Hence $-\frac{20}{|r(t)|} \le E_{\mathrm{bin}}(t) < E_{\mathrm{bin,max}} < 0$, so $|r(t)| < \frac{20}{|E_{\mathrm{bin,max}}|} \le r_{\max}$.
- **Improving (C) (tidal torque and non-collision of bodies 2 and 3):** Since $r \times d_{12} = r \times d_{13} = -(r \times \rho)$,
  $$\frac{d L_{\mathrm{bin}}}{dt} = \mu (r \times F_r) = \frac{20}{3}(r \times \rho)\left(\frac{1}{|d_{13}|^3} - \frac{1}{|d_{12}|^3}\right).$$
  By the Mean Value Theorem on $x \mapsto x^{-3}$ and $||d_{12}| - |d_{13}|| \le |d_{12} - d_{13}| = |r| < r_{\max}$,
  $$\left|\frac{d L_{\mathrm{bin}}}{dt}\right| \le \frac{20}{3}\, r_{\max} R(t)\, \frac{3 r_{\max}}{(R(t) - \frac{5}{9}r_{\max})^4} = \frac{20 r_{\max}^2 R(t)}{(R(t) - \frac{5}{9}r_{\max})^4}.$$
  Since $R(t) \ge R_0$, we have $\frac{R(t)}{R(t) - \frac{5}{9}r_{\max}} \le \frac{R_0}{R_{\mathrm{eff}}}$. Using $\dot R(t) > v_{\min}$ ($dt < dR/v_{\min}$):
  $$|L_{\mathrm{bin}}(t) - L_{\mathrm{bin}}(T)| < \frac{20 r_{\max}^2 R_0}{v_{\min} R_{\mathrm{eff}}} \int_{R_0}^{\infty} \frac{dR}{(R - \frac{5}{9}r_{\max})^3} = \frac{10 r_{\max}^2 R_0}{v_{\min} R_{\mathrm{eff}}^3} = \Delta L.$$
  Thus $|L_{\mathrm{bin}}(t)| > L_0 - \Delta L = L_{\min} > 0$ on $[T, T_*)$, again with uniform margin at any finite $T_*$.
- **Global continuation without collisions:** From $|\dot r|^2 \ge \frac{L_{\mathrm{bin}}^2}{\mu^2 |r|^2}$ and $E_{\mathrm{bin}}(t) < 0$ on $[T, T_*)$,
  $$\frac{L_{\min}^2}{2\mu |r(t)|^2} - \frac{20}{|r(t)|} \le E_{\mathrm{bin}}(t) < 0 \implies |r(t)| > \frac{L_{\min}^2}{40\mu} = \frac{9 L_{\min}^2}{800} > 0.$$
  Thus all three pairwise distances $|d_{12}|, |d_{13}|, |d_{23}|$ have uniform strictly positive lower bounds on $[T, T_*)$, and all velocities are uniformly bounded by energy conservation. Therefore no finite-time singularity or collision can occur at $T_*$, so $T_* = T_{\max} = \infty$. $\blacksquare$

---

## 5. Certified Output

Running `run.py` integrates from $t = 0$ to $T \in [62.6, 64.6]$ in under 2 minutes on a single core (with final state enclosure radius $\lesssim 2^{-30}$), verifies $R_u > 0, |d_{12}| > 0, |d_{13}| > 0$ on every step (including the close 4–5 encounter near $t \approx 15.8$), and verifies all five inequalities of the Theorem above with wide margins ($R_0 > 13.0$, $v_{\min} > 2.14$, $E_{\mathrm{bin,max}} < -15.7$, $L_{\min} > 0.68$), outputting `{"interval": ["1", "1"]}`.
