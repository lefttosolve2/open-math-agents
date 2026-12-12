# Certified Upper Bound `lambda_3 <= 9265/1000 = 9.265` for 3D Fixed Polycubes (Simple Cubic Lattice Site Animals)

## Result
`run.py` certifies in **100% exact `fractions.Fraction` arithmetic** (pure Python stdlib, zero floating-point approximation) that the growth constant of fixed 3D polycubes (site animals on $\mathbb{Z}^3$, OEIS A001931) satisfies:

$$\lambda_3 \le \frac{9265}{1000} = 9.265$$

improving the baseline upper bound `9.3835` by **`0.1185`** (`~11.4%` of the remaining gap to the numerical estimate `~8.3468`). Combined with the established baseline lower bound `6.5542`, this yields the certified enclosure `["65542/10000", "9265/1000"]`.

## Proof Outline
1. **Canonical Root & Deterministic Block-BFS Exploration on $\mathbb{Z}^3$:** Every fixed polycube $P$ of size $n$ has a unique translation whose lexicographically smallest cell under $(x,y,z)$ is $(0,0,0)$. Its three strictly smaller neighbors $(-1,0,0), (0,-1,0), (0,0,-1)$ are guaranteed empty (decided). Starting at $(0,0,0)$, `Explore(u)` deterministically expands up to $k=2$ occupied cells in compact BFS order (always popping the frontier cell with the fewest undecided neighbors), marks all 6 neighbors of each expanded cell as `Decided`, and recursively calls `Explore(v)` on the remaining discovered frontier cells in deterministic order.
2. **Monotone Face-Diagonal Window & Injective Grammar:** At each recursive call `Explore(v)`, we retain the canonical 18-cell local window (6 immediate neighbors plus the 12 face-diagonal distance-2 neighbors adjacent to undecided Ring-1 cells), canonicalized under the 48-element octahedral symmetry group $O_h$. Dropping any decided cells outside this window is a monotone relaxation, and once `Explore(v)` returns, all 6 neighbors of $v$ are guaranteed `Decided` before the next sibling begins. Because every cell of $P$ is discovered exactly once and every binary neighbor choice is recorded unambiguously, the map from fixed polycubes of size $n$ to derivation trees of weight $n$ in the resulting 17-state positive polynomial grammar $Y_s(z) = P_s(z, Y)$ is injective, so $A_3(n) \le [z^n] Y_{\mathrm{root}}(z)$ for all $n \ge 1$.
3. **Exact Rational Power-Series Dominance:** `run.py` constructs the complete 17-state polynomial system from scratch and checks in exact `fractions.Fraction` arithmetic that $P_s(r, y) \le y_s$ for all 17 states at $r = 1000/9265$ with explicit $y \in \mathbb{Q}_{>0}^{17}$. By monotone iteration from $Y^{(0)}=0$, $Y_{\mathrm{root}}(r) \le y_{\mathrm{root}} < \infty$, proving $\lambda_3 = \lim_{n\to\infty} A_3(n)^{1/n} \le 1/r = 9265/1000 = 9.265$.
4. **Independent Sanity Check:** `run.py` also verifies $[z^n] Y_{\mathrm{root}}(z) \ge A_3(n)$ for $n = 1..5$ against exact OEIS A001931 counts (`1, 3, 15, 86, 534`).
