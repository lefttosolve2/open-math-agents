# Certified Enclosure for the Connective Constant of Self-Avoiding Walks on $\mathbb{Z}^3$ ($\mu_3$)

**Certified interval:**

$$\frac{46307}{10000} \le \mu_3 \le \frac{59233}{12500} \qquad (4.6307 \le \mu_3 \le 4.73864)$$

This enclosure has width $0.10794$, improving **both** published state-of-the-art endpoints simultaneously and narrowing the published interval $[4.572140, 4.7387]$ (Hara--Slade--Sokal 1993; Pönitz--Tittmann 2000; width $0.16656$) by **$35.2\%$**:

- **Lower bound:** $+0.05856$ above the 33-year-old record $4.572140$ of Hara, Slade, and Sokal (1993), closing $52.3\%$ of the entire lower-bound gap to the Monte Carlo estimate $\mu_3 \approx 4.68404$ (Clisby 2013).
- **Upper bound:** $4.73864 < 4.7387$ (Pönitz and Tittmann 2000).

## 1. Lower Bound ($\mu_3 \ge 46307/10000 = 4.6307$)

### Weighted Memory-$m$ Hölder Loop-Erasure Inequality
From the memory-2 loop-erasure identity of Hara, Slade, and Sokal (1993, eq. (2.18)), for $\beta \in (0, 1/5)$:

$$\chi_2(\beta) = \sum_{\eta \in \Omega(0, \cdot)} \beta^{|\eta|} \prod_{j=0}^{|\eta|} \tilde{C}_2^{\eta[0, j);\; \eta(j+1)}(\eta(j), \eta(j); \beta),$$

where $\Omega(0, \cdot)$ is the set of self-avoiding walks from the origin and $\tilde{C}_2^{A; e}(0, 0; \beta)$ is the generating function of memory-2 loops at $0$ avoiding the taboo set $A$ and whose penultimate vertex is not $e$. Relaxing $\eta[0, j)$ to the preceding $k = 8$ sites $\eta[j-k, j)$ (for $j \ge k$) and using monotonicity in $\beta \uparrow 1/5$ yields $\limsup_{n \to \infty} S_8(n)^{1/n} \ge 5$, where

$$S_8(n) = \sum_{\eta \in \Omega_n} \prod_{j=8}^{n-1} w\bigl(\eta[j-8, j],\, \eta(j+1)\bigr), \qquad w(u, e) = \tilde{C}_2^{A_8(u); e}(0, 0; 1/5).$$

Applying Hölder's inequality with conjugate exponents $p = 16/15$ and $q = 16$ ($\alpha = 1/16$) and then relaxing $\Omega_n$ in the second factor to the set $\Omega_{n, 9}$ of memory-9 walks (forbidding loops of length $\le 9$) gives:

$$S_8(n) \le c_n^{15/16} \left(\sum_{\eta \in \Omega_{n, 9}} \prod_{j=8}^{n-1} w_j(\eta)^{16}\right)^{1/16} \implies 5^{16} \le \mu_3^{15} \cdot \rho\bigl(T_9(1/16)\bigr),$$

where $T_9(1/16)$ is the $8{,}453$-state $O_h$-canonical weighted memory-9 transfer matrix with edge weights $w(u, e)^{16}$.

### Zero-Trust Certification
1. **3D Lattice Green's Function:** `run.py` encloses all 286 needed values of $G(a, b, c) = C_0(0, (a,b,c); 1/6) = 3 \int_0^\infty e^{-3u} I_a(u) I_b(u) I_c(u)\,du$ ($0 \le a \le b \le c \le 10$) directly in `mpmath.iv` via 4-point Gauss--Legendre quadrature on $[0, 36]$ (with the exact derivative bound $|F^{(8)}| \le 6^8$ from $f_n'(u) = \frac{1}{2}(f_{n-1} + f_{n+1}) - f_n$) plus exact analytical integration of the hypergeometric asymptotic polynomial on $u \ge 36$ ($s = u^{-1/2} \in [0, 1/6]$) with explicit elementary remainder bounds.
2. **Taboo Loop Enclosures:** Using $C_2(0, x; 1/5) = \frac{4}{5} C_0(0, x; 1/6)$ (HSS eq. (2.14)), eq. (3.13), and eq. (3.18), all $39{,}640$ $O_h$-canonical taboo loop values $\tilde{C}_2^{A_8; e}(0, 0; 1/5)$ are enclosed sequentially via rigorous Neumaier--Rump interval linear-system certification (Banach contraction verification $\|\Gamma\|_\infty < 0.1$) with outward-rounded IEEE-754 error margins.
3. **Spectral Radius & Final Check:** Outward-rounded Collatz--Wielandt bounds $\rho(T_9(1/16)) \le R_{\text{upper}}$, and `mpmath.iv` verifies $(46307/10000)^{15} R_{\text{upper}} \le 5^{16}$.

## 2. Upper Bound ($\mu_3 \le 59233/12500 = 4.73864$)

`run.py` constructs the exact reachability-pruned memory-14 SAW automaton on $\mathbb{Z}^3$ modulo the 48-element octahedral group $O_h$. Each state stores only those past vertices $p$ whose Manhattan distance $\|p\|_1$ does not exceed their remaining expiry budget $b = 14 - \text{age}(p)$ (any dropped vertex is physically unreachable before expiring from the 14-step window, so the accepted language is identical to all memory-14 walks). This collapses the automaton to $759{,}773$ states and $3{,}122{,}790$ edges. An untrusted float64 power iteration produces a candidate vector quantized to positive integers $v_i \in [1, 10^{10}]$, and `run.py` verifies in bit-exact `int64` arithmetic (with an explicit overflow guard) that $12500 (A_{14} v)_i \le 59233 v_i$ for every state $i$, proving $\mu_3 \le \mu_{14} \le 59233/12500$.

## Reproducibility

```bash
python3 -I run.py
```

Outputs `{"interval": ["46307/10000", "59233/12500"]}` in ~80 seconds using Python 3, NumPy, and `mpmath` (`~1.1 GB` peak RSS).
