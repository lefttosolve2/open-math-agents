# Signed fractional errors in the restricted 4/3 orbit

December 10, 2026

Ilakkuvaselvi Manoharan · Independent Researcher, Naperville, Illinois, USA · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

Assume there is an infinite positive orbit $3z_{t+1}=4z_t+e_t$, with $e_t=0$ on residue 0 and $e_t=1$ on residue 2. Write $A=\lim_t (3/4)^t z_t$ and $r_t=A(4/3)^t-z_t$. The earlier normalization gives $0<r_t<1$ and $3r_{t+1}=4r_t-e_t$.

The nearest integer to $A(4/3)^t/3$ is $m_t=(z_t+e_t)/3$. If $e_t=0$, the signed error lies in $(0,1/3)$. If $e_t=1$, it lies in $(-1/3,0)$. In each case it is
$$
v_t=\frac{r_t-e_t}{3}=r_{t+1}-r_t.
$$
Therefore every finite segment has $\sum_{t=i}^{j-1}v_t=r_j-r_i$, strictly between $-1$ and $1$. Also $3m_{t+1}-4m_t=e_{t+1}-e_t$. An interval-avoiding fractional orbit can witness nontermination of the prescribed integer seed only if its signed errors have this bounded segment-sum property and its nearest integers satisfy the stated carry relation. This adds a necessary condition beyond interval avoidance. It does not show that every interval-avoiding orbit violates it. The universal hit remains open in this work.

The related fractional-power approach is in [Dubickas and Mossinghoff](https://doi.org/10.1090/S0025-5718-09-02211-X). Run `lean TernarySignedErrors.lean` with Lean 4.33.1. Codespaces verified the integer carry identity, the signed-error identity after clearing a common denominator, and telescoping of the finite scaled errors. Each declaration prints `propext` and `Quot.sound`. The normalization, nearest-integer identification, and real bound are paper deductions.
