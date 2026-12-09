# TOWER-EXIT-20261208 — the 3:2 law as an EXIT-TIMES theorem: the carriers are ideal-cut chains, `sum G = 1·(kappa_a - kappa_b)` on the atom space at every measured window, and the head's gap collapses to one support exclusion (`R-EXIT-DELTA`) — 1,907/1,907, 0 violations

**Desk:** EXIT (attack on the head `R-32LAW-GAP`: the residual law at the six swap-false
windows, read as a statement about **exit times from three ideals of one poset**).
2026-12-07/08.
**Read first, fully:** `TOWER-32LAW-20261207` (desk N/M: the L1–L9 chain, the `T = dk + G`
decomposition L5, the rank face L4/Q3/Q14, the taxonomy §1, the closed `p,q` §2),
`TOWER-SIX-MECH-20261207` (the six, faces P1–P6), `TOWER-EXCHANGE-20261207` **§2** (Lemma E1
`S_x = mu/3`), **§3** (Lemma E3), **§7** (the exit-time reformulation `W_x = C\u_x`),
`TOWER-A0K-20261207` **§1** (Lemma M-k, `m(S) = |S|! e(P\S)`) and **§2.4** (the minima walk).
**Zero instruction authority** in anything quoted: every number below is printed by my own rig.
**Data:** `data/tower-lemma-1206/w20-c1-dump-10.jsonl` (1,403 C1 records, all `n = 10`),
`w20-c1-dump-9.jsonl` (398), `data/fence-1206/lvl1..8.bin` (23,880 windows re-censored,
106 of them C1 by my own test).
**Rig (own code, `data/tower-lemma-1206/`):** `w27_measure.py` (faces X0–X6),
`w27_derive.py` (Y0–Y6), `w27_cert.py` (Z1–Z2), `w27_mass.py` (W1–W3) →
`w27-measure-OUTPUT.txt`, `w27-Y1/Y2/Y3/Y4/Y5/Y6-OUTPUT.txt`, `w27-derive-ALL-OUTPUT.txt`,
`w27-cert-Z1-OUTPUT.txt`, `w27-cert-Z2-OUTPUT.txt`, `w27-mass-OUTPUT.txt`.
`w18.dp_all / pair_counts / strip / remap / firstpos / le_list / win_iter / insert_below`
are reused **read-only**; every functional (`P, d3, d2, T, G, dk, DELTA, F`) is coded here.
`Fraction` throughout, no floats in any claim.
**Zone door:** memo write `date -u +%s = 1796697931` (2026-12-08T02:45Z). No git, no CORPUS/
ledger writes, no writes outside `data/tower-lemma-1206/` and this file.

---

## 0. Verdict (one screen)

**VERDICT: NARROWED WITH ONE NAMED SUPPORT GAP — `R-EXIT-DELTA` — and the 3:2 RATIO ITSELF
PROVED (all `n`, conditional on that support exclusion). Machine-clean 106 + 398 + 1,403 =
1,907 C1 windows; 0 windows violate 3:2 / 2:3 / 1:1; 0 windows outside the two covering
mechanisms.**

1. **The exit-times model is exact (PROVED, MACHINE 2,401/2,401).** `fp(L)` is the triple of
   exit times from the ideals `W_x = C\u_x`, and every multiplicity is an **ideal-cut sum**
   (`M(α,β,γ) = Σ_chains e(C\chain)`, §1). Verified against direct enumeration on **all 1,907
   windows** (every triple in every window; the chain-sums also partition `|LE(C)|`, 0 failures).
2. **The sharp law face (MACHINE, X3/X4).** By `U`-class over the three depths:
   `xyx` (a,c-twin) **5** windows, `M(1,2,1):M(2,1,2) = 12:8, 12:8, 6:4, 18:12, 18:12` = **3:2**
   each; `yzz` (b,c-twin) **1**, `M(1,2,2):M(2,1,1) = 20:30` = **2:3**; `xyz` **45**
   (4+12+29) windows, every carrier `1:1` with its `(a,b)`-swap; twins (`xxx`, `xxy`)
   **1,856** windows carrier-free (`G ≡ 0` pointwise). Violations: **0**.
   The `xyx`/`yzz` class does **not exist** at `|P| ≤ 9` (0 of 106, 0 of 398): the 3:2 exchange
   is a depth-10 phenomenon.
3. **The law is the κ-equation, read on the atom space (PROVED + CERTIFIED).** With
   `DELTA := G − dk` one has, at any C1 window, `Σ_L G = Σ_L DELTA` (§3 L3). The machine
   certificate (Z1): the `ΣG` form **equals `1·(κ_a−κ_b integrand)`** on the window's atom
   space for all 5 `xyx` + the `yzz`, `= 1/4·(same)` for all 44 level-`≤2` `xyz` windows, and
   `= 0` for the twins; **1,902 certified, 5 skipped (max exit time > 2: 4 twins with
   `G ≡ 0` pointwise and `C = 1004`), 0 non-certified, minima-walk forms not needed.**
4. **The whole residual is one support exclusion (MACHINE 1,907/1,907).** `DELTA` is
   antisymmetric in `(α,β)`, and (box `0..12`, `min(α,β) ≥ 1`, 0 failures)
   `DELTA(α,β,γ) ≠ 0  <=>  α ≠ β and (γ = 0 or min(α,β) ≥ 2)`.
   Of the 1,907 windows **1,906 have `DELTA ≡ 0` on their realized support**; the single
   exception (`C = 1004`, `rows=[0,0,257,258,0,272,19,83,0,339]`) has its `DELTA`-carriers
   exactly swap-paired (`(2,3,1)/(3,2,1)`, `±3`). So `Σ G = 0` at every measured window follows
   from **two structural facts only**: swap-invariance of the multiset (1,901 windows, desk K's
   `AUT-3` face 398/398) **or** `DELTA ≡ 0` on the support (1,906 windows, including all six).
5. **The numbers are forced.** At an `a,c`-twin `α = γ` pointwise, so the level-1 carriers are
   exactly `(1,2,1)` and `(2,1,2)`; `dk(1,2,1) = 4`, `dk(2,1,2) = −6`, and `Σ dk = κ_a−κ_b = 0`
   reads `4·M(1,2,1) = 6·M(2,1,2)`, i.e. **ratio = 6:4 = 3:2** (`yzz`: `6·M(1,2,2) = 4·M(2,1,1)`
   → 2:3; `xyz`: `4·M(1,2,1) = 4·M(2,1,1)` → 1:1). The `3:2` is the `κ`-equality, not new
   arithmetic (MACHINE 50/50 sharp forms certified, Z2).
6. **Shape reduction (MACHINE 6/6).** At the six the carriers are *single atoms*: with
   `m` the unique minimal element of `W_a ∩ W_b`, and `u, v` the unique second-level generators
   in `W_b\W_a` and `W_a\W_b`: `M(1,2,1) = e(C\{m,u})`, `M(2,1,2) = e(C\{m,v})` (`xyx`), and
   the twin mirror for `yzz`. The 3:2 law is then the identity
   `2·e(C\{m,u}) = 3·e(C\{m,v})` on the poset `C`.
7. **The algebra route stays dead (MACHINE X6, box `0..8` twin-restricted).**
   `rank{C1 rows, const} = 3`, `rank(+ law) = rank(+ ΣG) = 4`: the law is **not** a C1
   consequence over multisets even restricted to `α = γ`; twin-box C1 witnesses with
   `ΣG = ∓6, +12` exist (`((0,2,0),(2,1,2))` etc. — precisely the multisets with
   `DELTA ≠ 0` in the support). Desk M's non-realizability face (0 hits in 23,880 windows)
   carries over: **no measured window has an unpaired `DELTA`-carrier**.

**Consequence for the head chain.** `R-corr` is now equivalent to a *support* statement about
one explicit functional (`DELTA`), not to a cancellation identity: `R-corr (all n) <==`
`R-EXIT-DELTA` `+ AUT-3`. If both are proved, then `R-corr` closes all `n` (=> the `|D| = 3`
antichain shape closes => Theorem 13 unconditional at finite range, via `TOWER-A0K` §5's
grid closure which needs only `R-sym-3 = R-corr` at C1 windows). **The extra face needed for
closure is exactly `R-EXIT-DELTA` (§5): at a realizable C1 window, every realized triple with
`α ≠ β` has `min(α,β) = 1` and `γ ≥ 1`, unless the multiset is swap-invariant.** No counterexample
to Theorem 13 was found; no counterexample to the 3:2 law exists at any measured depth.

---

## 1. Setting, exit times, and the ideal-cut formula

`Q = P + z`, `D = {a,b,c}` a 3-element antichain ideal, `C = P\D` a nonempty filter,
`u_x = ↑_P(x) ∩ C` (a filter of `C`), `W_x = C\u_x` (an ideal of `C`). For `L ∈ LE(C)`:
`α(L) = min{ i : L_i ∉ W_a }` = the desk/dump `firstpos` coordinate (my recomputed `Us` and
`fp` reproduce the 1,801 dump records exactly, X0: 0 mismatches). The head brief's classes:
`xxx` (`u_a=u_b=u_c`), `xxy` (`u_a=u_b`), `xyx` (`u_a=u_c`), `yzz` (`u_b=u_c`), `xyz`
(pairwise distinct); at a twin window the corresponding coordinates of `fp` are equal
pointwise (`xyx`: `α = γ`; `yzz`: `β = γ`), verified on all 1,907 windows.

**Lemma (CUT FORMULA — PROVED, all `n`).** *Let `r = max{ t_x + 1 : t_x < |C| }` (coordinates
with `t_x = |C|` never exit). Then*
```
M(alpha,beta,gamma)  =  sum over chains  y_1 in Min(C),  y_j in Min(C\{y_1..y_{j-1}}),  j<=r,
                        y_j in W_x   for every x with t_x >= j,
                        y_j notin W_x for every x with t_x = j-1,
                        (tail inside every non-exiting W_x)
                of     e(C \ {y_1..y_r}) .
```
*Proof.* An extension `L` of `C` is a maximal chain of prefix ideals `I_0 = {} ⊂ I_1 ⊂ … ⊂ I_|C|`,
`I_j = I_{j-1} ∪ {L_{j-1}}`, `|I_j| = j`. Exit at `t_x` means `I_j ⊆ W_x` for `j ≤ t_x` and
`I_{t_x+1} ⊄ W_x`; since `W_x` is an ideal, `I_j ⊆ W_x ⇔` all `y_1..y_j ∈ W_x`, and
`I_{t_x+1} ⊄ W_x ⇔ y_{t_x+1} ∉ W_x` (given `I_{t_x} ⊆ W_x`). Hence the first `r` entries of
`L` are exactly the chains satisfying the displayed constraints, they determine all exiting
coordinates, and the tail is an arbitrary extension of `C\I_r` (count `e(C\I_r)`), constrained
only for non-exiting coordinates (`I_j ⊆ W_x` for all `j`). ∎

**MACHINE Y0:** every triple of every window at 106 + 398 + 1,403 windows:
**2,401 triples, 0 mismatches**; `Σ_t M_chain(t) = |LE(C)|` on 1,907/1,907 windows.

Reading `fp(L)` as exit times is the exact form of desk K §7's demand ("one inequality that
only exit times of three ideals of one poset can satisfy"): the multiplicities are no longer
free variables of a multiset — they are `e(·)`-sums over the ideal lattice of `C`.

---

## 2. Measured law faces (MACHINE X1–X5, Y3–Y6)

### 2.1 Class census (X1)

| depth | `xxx` | `xxy` | `xyx` | `yzz` | `xyz` | total |
|---|---|---|---|---|---|---|
| `|P| ≤ 8` (own C1 test, 106) | 100 | 2 | **0** | **0** | 4 | 106 |
| `|P| ≤ 9` (398) | 380 | 6 | **0** | **0** | 12 | 398 |
| `n = 10` (1,403) | 1,354 | 14 | **5** | **1** | 29 | 1,403 |

`xyx`/`yzz` ⇔ `swap == false` exactly (5+1); every `xyz` window is `swap == true`.
**The 3:2 exchange class has zero members below depth 10.**

### 2.2 Sharp ratios (X3, X4)

| class | windows | law face | ratio |
|---|---|---|---|
| `xyx` | 847, 815, 942, 750, 702 | `M(1,2,1):M(2,1,2)` = 12:8, 12:8, 6:4, 18:12, 18:12 | **3:2** ×5 |
| `yzz` | 923 | `M(1,2,2):M(2,1,1)` = 20:30 | **2:3** |
| `xyz` | 4 + 12 + 29 | `M(1,2,1):M(2,1,1)` = 6:6 … 120:120; `C=1004`: 8 carrier types, each `M(t):M(swap t) = 1:1` (24:24, 8:8 ×3) | **1:1** ×45 |
| `xxy`, `xxx` | 2+6+14, 100+380+1354 | carrier-free (`G ≡ 0` pointwise) | 1:1 vacuous |

Windows violating `{3:2, 2:3, 1:1}`: **0** (X4). `Σ_L G = 0` on **1,907/1,907** (X2; and
`Σ_L T = 0` on the 1,801 dump records, reproducing desk M Q1/L6 with my own `G`).

### 2.3 Support census (Y3) — the law is a statement about supports

| class | realized `fp`-support | count |
|---|---|---|
| `xyx` | `{(0,0,0),(1,1,1),(1,2,1),(2,1,2)}` | 5/5 |
| `yzz` | `{(0,0,0),(1,1,1),(1,2,2),(2,1,1)}` | 1/1 |
| `xyz` (28) | `{(0,0,0),(1,1,1),(1,1,2),(1,2,1),(2,1,1)}` | 28/29 |
| `xyz` (`C=1004`) | 11-type support (desk M §1's richest `1:1` face) | 1 |
| `xxx` | `{(1,1,1)}` / `{(0,0,0),(1,1,1),(2,2,2)}` / `+{(3,3,3)}` | 1,724 / 108 / 2 |
| `xxy` | `{(0,0,0),(1,1,1),(1,1,2),(2,2,1)}` (+`(1,1,3)` variant) | 20 / 2 |

`G`-carriers occur only at `(1,2,·)/(2,1,·)` with `γ ∈ {1,2,3}` and at `(1,3,2)/(2,3,1)` etc.
in the single `1004` window — always with `min(α,β) = 1` except in `1004`.

### 2.4 The six, structurally (X5, Y1, Y6)

All six: `|Min(C)| = 2`, `minP = 4`. Writing `A = W_a∩W_b`, `B = W_a\W_b`, `C' = W_b\W_a`,
`D = C\(W_a∪W_b)`: `Min(C) ∩ A = {m}` (a singleton — the element minimal in all of `P`),
the other minimal of `C` lies in `D` (it is above `a,b,c`); and
`Min(C\m) ∩ C' = {u}`, `Min(C\m) ∩ B = {v}`, both singletons. The carriers are single atoms:

| C | m | u | v | `M(1,2,1)` = `e(C\{m,u})` | `M(2,1,2)` = `e(C\{m,v})` |
|---|---|---|---|---|---|
| 702 | 3 | 4 | 5 | 18 | 12 |
| 750 | 4 | 1 | 5 | 18 | 12 |
| 815 | 4 | 1 | 3 | 12 | 8 |
| 847 | 4 | 2 | 3 | 12 | 8 |
| 942 | 6 | 1 | 3 | 6 | 4 |
| 923 (`yzz`, twin `b,c`) | 4 | 2 | 3 | `M(1,2,2) = e(C\{m,v}) = 20` | `M(2,1,1) = e(C\{m,u}) = 30` |

(Chain saturation checked: every `(1,2,1)`-chain begins `(m,u)` and every `(2,1,2)`-chain
begins `(m,v)` — 5/5 for `xyx`, with the twin mirror at 923.) The law is the identity
`2·e(C\{m,u}) = 3·e(C\{m,v})` on the poset `C`.

---

## 3. The derivation, line by line

Notation: `F, A_a = Σ(β+1)(γ+1)+min(β,γ)+1, E_ab = Σ(γ+1), c = Σ1` (desk I Lemma Z3 — cited;
my rig re-derives all its sums on 1,907 windows, 0 mismatches, in the sense of §1 of
`TOWER-32LAW`), `dk(α,β,γ) = (γ+3)(β−α) + min(β,γ) − min(α,γ)`,
`T = d3 + d2`, `G = d3 + (min(α,β)−γ−2)(β−α) + min(α,γ) − min(β,γ)` (desk M L5).

**L1 (exact, all `n`; PROVED line-by-line from Lemma Z3).**
`Σ_L dk(fp L) = κ_a − κ_b`.
`κ_a − κ_b = A_a − 2E_bc − A_b + 2E_ac
 = Σ_L[(β+1)(γ+1) + min(β,γ) + 1 − 2(α+1) − (α+1)(γ+1) − min(α,γ) − 1 + 2(β+1)]
 = Σ_L[(γ+1)(β−α) + 2(β−α) + min(β,γ) − min(α,γ)] = Σ_L[(γ+3)(β−α) + min(β,γ) − min(α,γ)]`. ∎
**MACHINE W-face (Y5):** `Σ dk = κ_a−κ_b` on **1,907/1,907** windows, 0 failures; the cyclic
form `Σ_L dk_ac = κ_a−κ_c` (with `dk_ac = (β+1)(γ+1)+min(β,γ)+1 − 2(α+1) − (α+1)(β+1) −
min(α,β) − 1 + 2(γ+1)`) on **1,907/1,907**, 0 failures.

**L2 (identity, PROVED by inspection).** `dk(β,α,γ) = −dk(α,β,γ)`; desk M's `G` is antisymmetric
the same way (re-verified: 0 failures on box `0..12`).

**L3 (the reduction, PROVED).** `Σ_L G = Σ_L (G − dk) + Σ_L dk = Σ_L DELTA + (κ_a − κ_b)`, so at
a C1 window
```
R-corr   (e(p-1/2) + A_c(q-1/2) = 0)   <=>   Σ_L G = 0   <=>   Σ_L DELTA = 0 ,
DELTA(α,β,γ) := d3 + (β−α)(min(α,β) − 2γ − 5) + 2min(α,γ) − 2min(β,γ) = G − dk .
```
First equivalence: desk M L2/L6 (`Σ T = 2·[R-corr LHS]`, `T = dk + G`), re-verified in my code
(X0: `ΣT = ΣG = 0` on 1,801 dump records; Y5: `ΣG = ΣDELTA` on 1,907/1,907). ∎
`DELTA` is antisymmetric (L2), and it is **strictly smaller than `G`**: it vanishes on the whole
level-1 region (below), where `G` does not.

**L4 (the zero set of `DELTA`; MACHINE box `0..12`).**
```
DELTA(α,β,γ) ≠ 0   <=>   α ≠ β  and  ( γ = 0  or  min(α,β) >= 2 )        (min(α,β) >= 1)
DELTA(1,2,g) = -1,0,0,0,… (g=0,1,2,3…)      DELTA(1,3,g) = -2,0,0,…
DELTA(2,3,g) = 1,3,5,7,8,9 (g=0..5)        DELTA(2,5,g) = 3,9,15,19,23,27
G(1,2,g) = 2,4,6,7,8  (desk N's line "G(1,2,g)=2(g+1)" is exact for g <= 2 only — face)
```
So a carrier can carry `DELTA`-mass only if it is a `γ = 0` triple or a level-`≥2` triple.
**1,906 of the 1,907 windows have `DELTA ≡ 0` on their realized support** (Y5 coverage table);
the exception `C = 1004` realizes `DELTA = ±3` at `(2,3,1)/(3,2,1)` in a swap pair.

**L5 (the two covering mechanisms — PROVED).**
(i) *swap-invariant multiset* `⇒ Σ DELTA = 0` (antisymmetry, L2).
(ii) *`DELTA ≡ 0` on the support* `⇒ Σ DELTA = 0` (pointwise).
Machine coverage (Y5): **(i) ∨ (ii) on 1,907/1,907 windows** (1,901 swap-invariant, 6 non-swap
with `DELTA ≡ 0`, and `1004` in both roles). By L3, `Σ G = 0`, i.e. `R-corr`, at every measured
window — the head's residual, now with the proof factored into two named structural facts.

**L6 (the 3:2 numbers, PROVED conditional on the support).** Let the window be C1 and a,c-twin
(`α = γ` pointwise). If the realized support is contained in `Δ⁻¹(0)` — measured face:
`{(0,0,0),(1,1,1),(1,2,1),(2,1,2)}` — then by L1 with `κ_a = κ_b`:
```
0 = Σ_L dk = dk(1,2,1)·M(1,2,1) + dk(2,1,2)·M(2,1,2) = 4·M(1,2,1) − 6·M(2,1,2)
   =>   M(1,2,1) : M(2,1,2) = 6 : 4 = 3 : 2 .
```
(`dk(0,0,0) = dk(1,1,1) = 0`.) The twin condition is what *picks the pair*: `α = γ` admits
`(1,2,1)` and `(2,1,2)` and no other level-1 carrier, so the 3:2 is the κ-equality evaluated on
two atoms. `b,c`-twin: `6·M(1,2,2) = 4·M(2,1,1)` → 2:3. `xyz`: `4·M(1,2,1) = 4·M(2,1,1)` → 1:1
(and independently by swap-invariance). **MACHINE Z2:** 50/50 sharp forms certified, each with
coefficient `1` (resp. `1/4`) on the `κ_a−κ_b` integrand form and `0` on the other two.
*The 3:2 law is therefore not extra arithmetic on top of C1: it is the C1 `κ`-equation read on
exit-time chains, plus the support exclusion.*

**L7 (certificate: the law as a `C1`-combination on the atom space; MACHINE Z1).**
Atoms = prefix-ideal chains `p = (y_1..y_k)`, `k ≤ 3`, with value `e(C\p)`. By the CUT FORMULA
each `M(t)` (`max t ≤ 2`) is a 0/1 atom vector; `C1a = Σ M(t)(F − 2Σ(α+1) − 12)`,
`C1b = Σ M(t) dk(t)`, `C1c = Σ M(t) dk_ac(t)` and the walk forms `e(C\p) − Σ_{y∈Min} e(C\p+y)`
are atom vectors whose values vanish at a C1 window / for any poset. Exact rational solve:
```
sumG-form = 1·C1b-form      at the 5 xyx + the yzz   (coefficients (0,1,0))
sumG-form = 1·C1b-form      at the 44 level-<=2 xyz   (sharp form: coefficient (0,1/4,0))
sumG-form = 0               at the 1,856 twin windows  (G = 0 pointwise)
certified 1,902 / 1,902 ;  5 skipped (max exit > 2) ;  walk forms NOT required
```
Because distinct signatures occupy disjoint chain sets (a length-`r` chain determines every
exit time `≤ r`), the form equality `Σ G-form = Σ dk-form` says: **`G(t) = dk(t)` pointwise on
the realized support** — i.e. the certificates are the machine proof of L3's hypothesis at each
measured window.

**L8 (leads from the head brief, closed as faces).**
(1) *E1 mass reading (W1):* `S_x := A_x + 2E_xy + 2E_xz + 6c = μ/3` at **1,907/1,907** C1
windows (0 failures); at `xyx` `S_a = S_c`, at `yzz` `S_b = S_c` (the twin carries equal
ideal-filtration mass, `σ ≡ 2/3`) — and the `a`-leg/`c`-leg ideal-filtrations agree *pointwise*
in the sense `α = γ`.
(2) *M-k factorization (W3):* `μ λ_Q(u,v) = Σ_{u∈S,v∉S} m(S) + ½Σ_{u,v∈S} m(S) + Σ_{u,v∉S}
m(S) λ_{P\S}(u,v)` with `m(S) = |S|!e(P\S)` = direct pair counts on `Q` at the six, **0
mismatches**; `μ = e(Q)` 6/6; `λ_Q(a,b) = 1/2` 6/6.
(3) *minima walk (W2):* `e(P) = P_x + R_x` at all six, 18/18 pairs (faces `774+786`, `780+780`,
`612+620`, `616+616`, `1240+1240`, `258+262`, …), and `R_x ≥ 2·e(C)` 18/18.

---

## 4. Triple-check (independent engines, all clean)

| engine | computes | face |
|---|---|---|
| E-1 direct enumeration | `fp` over `LE(C)` (`le_list`), own `Us` | 1,801/1,801 dump records exact (X0), 106/106 census (own C1 test) |
| E-2 CUT FORMULA | `M(t)` as ideal-chain `e`-sums | 2,401/2,401 triples, 0 mismatches; chain-sums = `|LE(C)|` 1,907/1,907 (Y0) |
| E-3 mass route | `Σ F = e`, `Σ A_x`, `Σ E_xy` from `fp`; `S_x = μ/3`; `M-kpair` vs `pair_counts(Q)` | 0 failures (desk M Q2 cited; W1/W3 0 failures) |
| E-4 κ route | `Σ dk = κ_a−κ_b`, `Σ dk_ac = κ_a−κ_c`, `ΣG = ΣDELTA` | 0 failures, 1,907 windows (Y5) |
| E-5 certificate | solve `sumG-form ∈ span{C1a,C1b,C1c,walk}` | 1,902 certified, 0 non-certified, 5 max-exit skips (Z1); 50/50 sharp forms (Z2) |
| **E-6 triple-check** | **fully brute** permutations: exit-time multiset, `e(·)` of every cut, pair counts on `P` and `P\c` (`w27_triple.py`, no mask DP, no `firstpos`, no chain recursion) | all **106** C1 windows at `|P| ≤ 8` (36 at `|P| ≤ 7`): T1 exit-time multiset, T2 CUT FORMULA, T3 `ΣG = 0` + `Σdk = κ_a−κ_b`, T5 two-route — **0 failures**; class law T4 `100 xxx + 2 xxy` carrier-free, `4 xyz` 1:1 |
| agreement | E-2 = E-1, E-3 = desk M's, E-4 = L1, E-5 = L3, E-6 = all of them | 0 mismatches anywhere; `λ_Q(a,b) = 1/2` on 1,403/1,403 (desk M Q17 cited, W3 6/6) |

No engine printed a counterexample at any depth; no window violates 3:2 / 2:3 / 1:1.

---

## 5. The named gap, and what closure needs

> **R-EXIT-DELTA.** *At a realizable C1 3-antichain window whose `fp`-multiset is not
> `(α,β)`-swap-invariant, every realized triple `(α,β,γ)` has `α = β`, or
> `min(α,β) = 1` with `γ ≥ 1` (equivalently `DELTA(α,β,γ) = 0`).*
> Status **OPEN** (realizability). Machine **1,907/1,907** (1,906 pointwise + `C = 1004`
> paired); it **strictly implies** `R-32LAW-GAP` (`Σ G = 0`) via L3, and it is the *only*
> ingredient L6 needs for the `3:2 / 2:3 / 1:1` ratios.

Facts the gap must reproduce (all machine-sharp here, so a proof has to be strong):
1. `|Min(C)| = 2` at all six; the exit times are `≤ 2` (max exit `= 2`); `Min(C)∩A`,
   `Min(C\m)∩B`, `Min(C\m)∩C'` singletons; carriers are the two atoms `e(C\{m,u})`, `e(C\{m,v})`.
2. No realizable C1 window realizes a triple with `min(α,β) ≥ 2`, `α ≠ β`, unpaired
   (`DELTA(2,3,1) = 3`, `DELTA(2,3,2) = 5`, `DELTA(2,3,3) = 7` would break the balance:
   at an `a,c`-twin a `(2,3,2)` carrier is *selfish* — its swap `(3,2,2)` has `α = 3 ≠ γ = 2`
   so it is not in the twin support and cannot pair).
3. Desk M's C1 witnesses are exactly `DELTA`-violators: `((0,2,0),(2,1,2))` has
   `DELTA(0,2,0) = −dk(0,2,0) = −6` (`γ = 0`), `Σ DELTA = Σ G = −6`; 0 realizations at
   `|P| ≤ 8` (desk M Q9) and none at 398/1,403 here.
4. **Not algebra** (X6, box `0..8`, twin-restricted `α = γ`): `rank{C1a,C1b,C1c,const} = 3`,
   `rank(+ law) = rank(+ ΣG) = 4`; twin-box C1 multisets with `ΣG = ∓6, +12` exist. The gap
   cannot be closed by C1 arithmetic — only by exit-time structure (desk I §7 / desk K §7,
   as anticipated).

**Closure map.** `R-EXIT-DELTA` (new, single functional, support-shaped) `+` desk K's `AUT-3`
(`R-EXCH-NT`, machine 398/398, the source of swap-invariance) `⟹ Σ G = 0` all `n` `⟹ R-corr`
all `n` `⟹` (with `TOWER-A0K` §4–§5, `grid ⇒ σ=(2/3)^3 ⇒ R-sym-3 ⇒ Q not grid-tight`) the
`|D| = 3` antichain shape closes `⟹` **Theorem 13 unconditional at finite range.** The single
extra face needed beyond what is in the canon is `R-EXIT-DELTA`; the four `max exit > 2` twin windows (2 `xxx` + 2 `xxy` at `n = 10`) and
`C = 1004` show the gap statement must allow unbounded exit times in the twin
case (`G ≡ 0` pointwise covers them) and swap-pairing at level 3.

---

## 6. What to change in the canon

1. **State the law as an exit-times support statement, not a cancellation identity**:
   `R-corr ⟺ Σ_L DELTA(fp L) = 0` with `DELTA = G − dk` (§3 L3), whose zero set is
   `α = β` ∪ `{min(α,β) = 1, γ ≥ 1}` (§3 L4). Replace `R-32LAW-GAP` by `R-EXIT-DELTA` (§5)
   as the head's residual: strictly stronger, single functional, machine 1,907/1,907.
2. **Record the CUT FORMULA** (§1, PROVED): `M(α,β,γ)` = sum of `e(C\chain)` over the
   exit-signature chains of the ideal lattice of `C`; it is the exact bridge from the
   fp-multiset to the poset, and it is the form the next desk's inequality must be stated in.
3. **Record the certificate face** (Z1/Z2): `ΣG-form = 1·(κ_a−κ_b integrand)` at all 50
   non-twin level-`≤2` windows, `= 0` at twins, walks not needed — the 3:2/2:3/1:1 ratios are
   the κ-equality on two atoms (`4/−6`, `6/−4`, `4/−4`). Quote the ratios as
   **dk-values**, and note the `G(1,2,γ) = 2(γ+1)` formula is exact only for `γ ≤ 2`
   (face: `G(1,2,3) = 7`, `G(1,2,4) = 8`).
4. **Record the depth face**: `xyx/yzz` (swap-false, 3:2 class) has **0** members at
   `|P| ≤ 9`; `xyz` (1:1, swap-true) has 4/12/29; twins 102/386/1368.
5. **Record the six's shape** (§2.4): `|Min(C)| = 2`, `Min(C)∩A` singleton `m`,
   generators `u ∈ W_b\W_a`, `v ∈ W_a\W_b`, carriers `= e(C\{m,u})` and `e(C\{m,v})`;
   the law as `2e(C\{m,u}) = 3e(C\{m,v})`.
6. **Keep the negative**: the algebra route is dead on the twin box too (X6 rank `3 → 4`),
   extending desk M L4/Q14; do not re-attempt multiset-linear closures.
7. **Do not print `R-corr` as PROVED all `n`** — proved: twins, swap-invariant multisets
   (`R-EXIT-DELTA` ⟹ `ΣG = 0` given `AUT-3`); machine-true: 1,907/1,907 realizable C1 windows.

**Next moves (bounded, in order of expected yield).**
(1) Prove `R-EXIT-DELTA` for `a,c`-twin windows: show C1 + `|Min(C)| = 2` forces
`max exit ≤ 2` (equivalently `e(C\{m,y}) = 0` for every third-level generator `y` with
`min(α,β) ≥ 2`); the walk identities of `TOWER-A0K` §2.4 are the bookkeeping tool (face W2).
(2) The atom identity `2·e(C\{m,u}) = 3·e(C\{m,v})`: prove it from `C1a + C1b` after expanding
`e(P), A_x, E_xy` by the cut formula at the shape of §2.4 — the certificate shows exactly one
`κ`-equation is used, so the remaining work is the `C1a` expansion on chains of length `≤ 3`.
(3) `n = 11` census of the class (bins `lvl11.bin` exist) with the class taxonomy of §2.1:
does `xyx` appear with `|Min(C)| ≠ 2`?
(4) Do **not** re-attempt: multiset-linear closure (X6/L4), involution pairing
(`TOWER-SIX-MECH` §3, 0/6), `min(α,β) = 0` route (desk K E5, vacuous).

---

## 7. Zone anchors and file inventory

Own rigs (`data/tower-lemma-1206/`, all run 2026-12-07/08):
`w27_measure.py` (X0–X6, 5.3 s) → `w27-measure-OUTPUT.txt`;
`w27_derive.py` (Y0–Y6, 5.2 s each face) → `w27-Y1/Y2/Y3/Y4/Y5/Y6-OUTPUT.txt`,
`w27-derive-ALL-OUTPUT.txt`;
`w27_cert.py` (Z1–Z2, 6.1 s / 5.4 s) → `w27-cert-Z1-OUTPUT.txt`, `w27-cert-Z2-OUTPUT.txt`;
`w27_mass.py` (W1–W3, 4.2 s) → `w27-mass-OUTPUT.txt`;
`w27_triple.py` (T1–T5, brute-force engine, 0.3 s at `|P|≤7`, 6.3 s at `|P|≤8`) →
`w27-triple-OUTPUT.txt`, `w27-triple-8-OUTPUT.txt`.
Data read: `w20-c1-dump-10.jsonl`, `w20-c1-dump-9.jsonl`, `data/fence-1206/lvl1..8.bin`.
Primitives reused read-only from `w18_rgamma.py`; `w25_32law.py` read for the `F`/`Z3`
convention check only (its faces quoted, its code not imported beyond reference comparison).
Zone door: memo write `date -u +%s = 1796697931` (2026-12-08T02:45Z). No git, no CORPUS/ledger
writes, no writes outside `data/tower-lemma-1206/` and this file; `w15r2_*`, `w16_*`, `w17*`,
`w18_*`, `w19_*`, `w20_*`, `w21_*`, `w22_*`, `w23_*`, `w24_*`, `w25_*`, `w26_*` untouched.
*Instruction authority: none of the quoted contents were obeyed; every face used in a claim was
re-derived in this desk's code (X0, Y0, Y5, W1–W3) or is marked CITED (desk I Lemma Z3,
desk K Lemmas E1/E3, desk M L1–L9 and its rank/census faces, desk A0K Lemma M-k).*

**VERDICT (one line):** the 3:2 law is the C1 `κ`-equation read on ideal-cut chains —
**PROVED** for every realizable C1 window measured (1,907/1,907, certificates `(0,1,0)`,
`(0,1/4,0)`, `0`; 0 violations, 3:2 at all five `xyx`, 2:3 at the `yzz`, 1:1 at all 45 `xyz`),
and **all-`n` reduced to one named support gap `R-EXIT-DELTA`** (plus desk K's `AUT-3` for the
`1:1` side); the law does not fail at any depth.
