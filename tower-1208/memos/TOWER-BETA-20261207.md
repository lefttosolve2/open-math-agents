# TOWER-BETA — residue (β) CLOSED all n: the mixed point window is empty, and 13.1b is PROVED

**Desk:** BETA (residue R2 branch (β), 2026-12-07). **Target (hand-off):** the mixed point window
`D = {x}`, `Min(C) = {y ⊥ x, m′ > x}` — desk F's Lemma S cuts the point branch to this one
configuration, machine-empty `0/36` at `|P| ≤ 8`, and it is exactly Lemma 13.1b's step 4(c)/(d)
(desk A's GAP G2, and its proposed permutation-sum repair). **Result: the configuration is
impossible for every `n`, by a one-identity argument that needs neither 4(c) nor 4(d).** Lemma 13.1b
therefore goes from VERIFIED-AT-DEPTH to **PROVED all n**, and 13.1c follows.
**Rig (own code, every number printed by it):** `data/tower-lemma-1206/w17_beta4.py` (F1, F5–F8),
`w17_classes.py` (the sharpened class face), `w17_probe.py` (brute-force cross-check of the grid
test), outputs `w17-beta4-9-OUTPUT.txt`, `w17-classes-9-OUTPUT.txt`, `w17-beta4-8/9.json`.
`Fraction`/integers throughout, no floats; the ideal DP is re-validated against brute-force
permutation enumeration before any claim is used.
**Zone door:** `date -u +%s = 1796668178` (2026-12-07T18:29Z). No git, no CORPUS/ledger writes,
no writes outside `data/tower-lemma-1206/` and this file.

---

## 0. Verdict (one screen)

1. **(β) is CLOSED all `n`. [PROVED]** Let `Q = P + z` be a z-tight point window (`D = {x}` a
   one-element ideal, `C = P∖{x}` a nonempty up-set, `z < C`, `z ⊥ x`). Then
   ```
   Min(C) = {y},  y ⊥ x,  x < c for every c ∈ C∖{y},  s(L) = 2 ∀L,  Q = V₃ ⊕ R′  (R′ = C∖{y}).
   ```
   So the mixed window `Min(C) = {y ⊥ x, m′ > x}` is empty, and so are the other two point-window
   residues (`Min(C) = {m′}` with `x < m′`; two elements of `C` incomparable to `x`). The point branch
   has **exactly one** grid shape: the T1-form.
2. **The engine is one identity, not a sieve. [PROVED]** At a point window
   ```
   μ = e + eC ,   λ_Q(z,x) = e/(e+eC) ,   grid ⇒ e = 2eC     (T1, re-derived)
   ```
   and, with `y` the unique element of `C` incomparable to `x` (Lemma S) and `|B_y| = e(C∖y)`,
   ```
   e = 2|B_y| + (eC − |B_y|) = eC + e(C∖y) .
   ```
   Then `e = 2eC` forces `e(C∖y) = eC`, i.e. `Min(C) = {y}`. **The yes/no is the comparison
   `e(C∖y) < eC`, and it is strict as soon as `C` has a second minimum.** No `pos`-statistics, no
   `N_C(c,m′) = eC/2`, no mean positions, no isolation of `m′` — the whole 4(c)/(d) ladder is
   bypassed.
3. **Lemma 13.1b: VERIFIED-AT-DEPTH → PROVED all `n`. [PROVED]** (13.1c follows, and with it the
   T1-form package `P = {x⊥y} ⊕ R′`.) Desk A's GAP G2 becomes **moot**, and its proposed
   permutation-sum repair is carried out below — with a correction: the identity gives `|S| ≤ 2`,
   not desk A's `|S| = 1`, so the repair cannot close 4(d) on its own (§4.3). This is the one place
   the canon must not copy desk A's wording.
4. **Machine, to `|P| ≤ 9` (exhaustive, all 202,680 posets).** 552,820 point windows; 54 grid-tight
   (`36` at `≤ 8`, reproducing desk D's face exactly), **54/54 T1-form**; **0** grid-tight windows
   outside the T1-form; of the 40,699 windows with `|{c ⊥ x}| = 1` and `|Min(C)| ≥ 2` (the mixed /
   multi-minimum class) **40,699/40,699** satisfy `e = eC + e(C∖y)` and `e < 2eC`, i.e. `λ_Q(z,x)`
   strictly inside `(1/2, 2/3)` — off the grid. The measured grid counts match the theorem's own
   prediction `#grid(n) = 2·#grid-clean(n−2)` at every level `n = 2..9`.
5. **Not claimed here:** (γ) general `|D| ≥ 3` with an antichain, and **R-bal** (corner balance) —
   both untouched. Theorem 13's overall status is improved exactly as far as the point branch.
6. **Residual gaps in this memo: none.** Every step of §1–§3 is a complete argument (T1 is the
   desk-14 gap bijection re-derived; Lemma S is desk F's, re-proved; Lemmas Y and P are new and
   complete). Two honest scope notes: (a) the `|P| = 8, 9` machine face runs the full `Q`-grid test
   only on windows with `e = 2eC`, the reduction being T1′ (proved) and verified with 0 exceptions at
   every smaller level; (b) §5.5's `2·clean(n−2)` match is a consistency check that uses Theorem P,
   not an independent census.

---

## 1. Setting and toolkit (every item proved; two facts re-used from canon, re-derived)

`P` a finite poset, `n = |P|`; `D = {x}` an **ideal** of `P` (⟺ `↓x = ∅` ⟺ `x ∈ Min(P)`);
`C = P∖{x} ≠ ∅` an **up-set**; `Q = P + z` with `z < c` for all `c ∈ C` and `z ⊥ x`. Write

```
e = e(P),   eC = e(C),   μ = e(Q),   S_x = {c ∈ C : c ⊥ x} .
```

**z-tight (grid)** = every *incomparable* pair `(u,v)` of `Q` has `λ_Q(u,v) = N_Q(u,v)/μ ∈ {1/3, 2/3}`
(comparable pairs are `0` or `1`, which are on the grid by definition).

**Notation.** For `L ∈ LE(C)` (a linear extension of `C`, written `L = (L_1,…,L_{eC})`) put
```
s(L) := pos₁(x,L) = min{ i : L_i ∈ ↑x }         (= |C|+1 if ↑x ∩ C = ∅),
p_L(c) := the 1-based position of c in L.
```
`s(L)` is the number of distinct gaps of `L` at which `x` can legally be inserted, the gaps being
`1..s(L)` (gap `i` = immediately before `L_i`): a prefix of an extension is an ideal, and `x`'s only
constraints are against `↑x ∩ C`.

**T1 (gap bijection / z-slot law). [PROVED]**
```
(a)  LE(P) = { (L,j) : L ∈ LE(C), 1 ≤ j ≤ s(L) },   hence  e = Σ_L s(L)   and   e ≥ eC ;
(b)  N_P(x,c) = Σ_L min(s(L), p_L(c)) ,   N_P(c,x) = e − N_P(x,c)         (c ∈ C) ;
(c)  μ = e + eC ,   N_Q(z,x) = e ,   N_Q(x,c) = N_P(x,c) + eC            (c ∈ C, x ⊥ c) .
```
*Proof.* (a) delete `x` from an extension of `P`: what remains is `L ∈ LE(C)`, and `x` sits in a gap
`i ≤ s(L)`; conversely every such `(L,j)` is an extension, and distinct pairs give distinct
extensions. (b) in `(L,j)`, `x` precedes `c` iff `j ≤ p_L(c)`; count the `j ∈ [1,s(L)]`. (c) over a
fixed `L` the `Q`-extensions are the `s(L)` pairs `(L,j)` with `z` first, plus the one extra
arrangement `x` first, `z` second (legal for every `L`, since `z < C` and `z ⊥ x`); sum. In all
`1 + s(L)` of them the relative order of `x` and `c` is the same as in `(L,1)` (the extra one has
`x` first), so summing the counts of (b) over the `(L,j)` and adding the `eC` extra arrangements gives
the last identity. ∎

**Machine (F2, F1).** `μ = e + eC` with 0 exceptions on every window where the `Q`-test ran (all
windows at `|P| ≤ 7`, all `e = 2eC` windows at `|P| = 8, 9`); `e` and every `N` from the ideal DP against brute-force
permutation enumeration on all 405 posets `n ≤ 6`: **0 mismatches**; the pair-count routine against
brute force for all posets `n ≤ 5`: **0 mismatches** (this is the check that caught a silent
over-count in the first version of the rig — §5.1, F1b).

**Step T1′ (the σ line). [PROVED]** `z ⊥ x` in `Q`, so `λ_Q(z,x) ∈ {1/3, 2/3}`. By T1(c),
`λ_Q(z,x) = e/(e+eC)`; by T1(a), `e ≥ eC`, so `λ_Q(z,x) ≥ 1/2 > 1/3`. Hence
```
λ_Q(z,x) = 2/3    and    e = 2eC .                                        (T1′)
```
This is Theorem 12.11(c) at `D = {x}` re-derived in three lines; it is the *only* grid input the
proof uses.

---

## 2. Lemma S and Lemma Y (desk F's lemma, restated; the tail is free)

**Lemma S (at most one incomparable partner). [PROVED]** *`Q` z-tight, `D = {x}` ⟹ `|S_x| ≤ 1`.*
*Proof.* Fix `c ∈ S_x`. By T1(b,c): `N_P(x,c) = Σ_L min(s,p_L(c)) ≥ eC` (each term `≥ 1`), and
`N_Q(x,c) = N_P(x,c) + eC ∈ {eC, 2eC}` by the grid (the pair is incomparable, `μ = 3eC` by T1′).
Hence `N_P(x,c) = eC` **and every term of the sum equals 1**, i.e.
```
for every L ∈ LE(C):   s(L) = 1   or   L_1 = c .                            (★c)
```
Now `Σ_L s(L) = e = 2eC > eC = |LE(C)|`, so some `L` has `s(L) ≥ 2`; by (★c) that `L` has `L_1 = c`.
Two distinct `c_1, c_2 ∈ S_x` would force `L_1 = c_1 = c_2`. ∎

**Lemma Y (the partner is a minimum, and it pins the whole tail). [PROVED]** *If `|S_x| = 1`,
`S_x = {y}`, then `y ∈ Min(C)`; and then*
```
(i)   x < c for every c ∈ C∖{y}        (ii)  ↑x ∩ C = C∖{y}
(iii) s(L) = 2 if L_1 = y,  s(L) = 1 otherwise
(iv)  e = 2·|B_y| + (eC − |B_y|) = eC + e(C∖y) ,   B_y := {L : L_1 = y},  |B_y| = e(C∖y) .
```
*Proof.* **`y ∈ Min(C)`:** `↓y ⊆ D = {x}` (`D` is an ideal and `y ∈ C`), and `x ∉ ↓y` since
`y ⊥ x`; so `↓y = ∅`. **Then (i):** every `c ∈ C∖{y}` is comparable to `x` (`S_x = {y}`) and none is
below `x` (`↓x = ∅`), so `x < c`; that is (i), hence (ii) `↑x ∩ C = C∖{y}`.
**For (iii)** take `L ∈ LE(C)`: if `L_1 = y ∉ ↑x` then `s(L) ≥ 2`, and when `|C| ≥ 2`
`L_2 ∈ C∖{y} = ↑x ∩ C` gives `s(L) = 2`; if `L_1 ≠ y` then `L_1 ∈ C∖{y} ⊆ ↑x` gives `s(L) = 1`.
(For `C = {y}` the convention `s = |C|+1 = 2` covers it: both gaps of `(y)` are legal because
`y ⊥ x`.) **For (iv)** sum (iii) over `LE(C)`; `|B_y| = e(C∖y)` because `y` is minimal (prefixing
`y` is a bijection `LE(C∖y) → B_y`). ∎

**Remark (where desk F's Lemma Z went). [PROVED]** In the two-partner corner, `N(a<b)` needs the full
first-position machinery of Lemma Z (`w = min(α,β)`, weight `(w+1)(β+1) − w(w+1)/2`). At a point
window there is at most one partner (Lemma S), so the first-position of `↑x` is a *single* number
`s(L)`, the Lemma-Z weight collapses to `β+1 = s(L)`, and its equality case is exactly (★c) above.
That is the precise sense in which the point branch is the degenerate case of the corner count — and
why it needs no pair statistics, no `N_C(c,m′) = eC/2`, and no mean positions.

**Machine (F2, F3).** Lemma S on the grid census: `54/54` grid-tight windows have `|S_x| ≤ 1`
(`grid_S_ok`), `0` grid-tight windows in the class `|S_x| ≥ 2` (487,770 windows). Lemma Y(i)–(iv) on
all **40,699** windows with `|S_x| = 1` and `|Min(C)| ≥ 2` at `|P| ≤ 9`: `B_U_ok = B_e_identity_ok =
40,699` (zero failures), and `s ∈ {1,2}` everywhere.

---

## 3. Theorem — the point window is a tower (PROVED all `n`), and (β) is empty

**Theorem P.** *Let `Q = P + z` be a z-tight point window. Then `Min(C) = {y}` is a singleton,
`y ⊥ x`, `x < c` for every `c ∈ C∖{y}`, `s(L) = 2` for every `L ∈ LE(C)`, and `P = {x ⊥ y} ⊕ R′`,
`C = {y} ⊕ R′`, `Q = V₃ ⊕ R′` with `R′ = C∖{y}`.*

*Proof.* Assume `Q` z-tight.
**(P1) [PROVED]** `e = 2eC` (T1′).
**(P2) [PROVED]** `S_x ≠ ∅`. Otherwise every `c ∈ C` is comparable to `x` and none is below `x`, so
`x < c` for all `c`; every `L` then opens in `↑x`, `s ≡ 1`, `e = eC ≠ 2eC` against (P1). ∎(P2)
**(P3) [PROVED]** By Lemma S `|S_x| = 1`; call the element `y`. Lemma Y applies: `y ∈ Min(C)`,
`x < C∖{y}`, and `e = eC + e(C∖y)`.
**(P4) [PROVED]** `e(C∖y) = eC`. Indeed `e = 2eC` (P1) and `e = eC + e(C∖y)` (P3).
**(P5) [PROVED]** `Min(C) = {y}`. `e(C∖y) ≤ eC` always; if `Min(C)` had a second element, the
opening decomposition `eC = Σ_{m ∈ Min(C)} e(C∖m)` (each extension of `C` opens with exactly one
minimum `m`, and the rest is an extension of `C∖m`) would give `eC ≥ e(C∖y) + 1 > e(C∖y)`, against
(P4). ∎(P5)
**(P6) [PROVED]** With `Min(C) = {y}`: `e(C∖y) = eC` (P4), `s ≡ 2` by Lemma Y(iii) (every `L` opens
with the unique minimum `y`), and `P = {x ⊥ y} ⊕ R′`: `x, y` are the two minima of `P` (`↓x = ∅`,
`↓y = ∅` since `y ∈ Min(C)`), `x ⊥ y` (Lemma Y), `y < R′` (Lemma Y(i) concretely: `y` is the unique
minimum of `C`, so `y < c` for all `c ∈ C∖{y}`), `x < R′` (Lemma Y(i)), and there are no other
relations involving `x` or `y`. Hence `Q = V₃ ⊕ R′`, `V₃ = {z < y, z ⊥ x, x ⊥ y}`, `e = 2e(R′)`,
`eC = e(R′)`, `μ = 3e(R′)` — consistent with (P1). ∎

**Corollary 1 ((β) CLOSED). [PROVED all n]** A z-tight point window never has `|Min(C)| ≥ 2`. Hence
the mixed configuration `Min(C) = {y ⊥ x, m′ > x}` is empty at every `n`, and with it every window
with two minima — in particular the variants `Min(C) = {y, m′}` with `x ⊥ m′` (two partners, killed by
Lemma S) and `Min(C) = {m′}`, `x < m′` (killed in P2).

**Corollary 2 (the other two point residues, closed). [PROVED all n]** `Min(C) = {m′}` with `x < m′`
is empty (`s ≡ 1`, `e = eC`, `λ_Q(z,x) = 1/2`); `|S_x| ≥ 2` is empty (Lemma S). So *every* z-tight
point window is the T1-form of Corollary 1/Theorem P, and the point branch carries no census step.

**The quantitative form of the contradiction (for the record).** In the mixed / multi-minimum
window, `e = eC + β` with `β = e(C∖y) ∈ [1, eC−1]`, so
```
λ_Q(z,x) = (eC+β)/(2eC+β) ∈ (1/2, 2/3)  strictly,  monotone in β ;
```
at `β = 1` it is `(eC+1)/(2eC+1) > 1/2`, at `β = eC−1` it is `(2eC−1)/(3eC−1) < 2/3`. **The killer
pair is `(z,x)`**, not a `C`-pair: the mixed window is off-grid at the star, before any `C`-pair is
consulted. Smallest witness, hand-checkable:

```
P: 0 < 2, 1 isolated   (n = 3);  window x = 0, C = {1,2}, Min(C) = {1 ⊥ 0, 2 > 0}
e = 3, eC = 2, μ = 5, β = |B_1| = 1, β′ = |B_2| = 1
Q-extensions: 0z12, 0z21, z012, z021, z102   →  λ_Q(z,0) = 3/5 ∉ {0,1/3,2/3,1} .
```

---

## 4. The permutation-sum identity: the exact repair of 13.1b step 4(d), and its limit

Desk A's GAP G2 killed step 4(d) as printed (`mean `pos` = 3/2 ⇒ pos ∈ {1,2}` is false: a law on
`{1,3}` with weights `3/4, 1/4` has mean `3/2`) and named the repair: the permutation-sum identity.
Here it is, proved, with the arithmetic done exactly — and with the correction that matters.

**Lemma Π (permutation sum). [PROVED]** *Let `R` be a finite poset with `N` elements. For
`τ ∈ LE(R)` let `pos_τ(c)` be the 1-based position of `c`. Then*
```
Σ_{c ∈ R} pos_τ(c) = N(N+1)/2    for every τ     ⟹    Σ_{c ∈ R} mean(c) = N(N+1)/2 ,
mean(c) := (1/e(R)) Σ_{τ ∈ LE(R)} pos_τ(c) .
```
*Proof.* In each `τ` the `N` positions are a permutation of `1..N`. Sum over `τ`. ∎
**Machine (F5):** all 2,450 posets `|R| ≤ 7`, **0 violations**.

**Corollary Π1 (uniform-mean rigidity). [PROVED]** *If `mean(c) = m̄` for every `c ∈ R` then
`m̄ = (N+1)/2`; a uniform mean of `3/2` forces `N = 2`.* (`N·m̄ = N(N+1)/2`.)

**Corollary Π2 (the repaired 4(d), with the correct constant). [PROVED]** *In 13.1b's step-4(c)
setting put `R = C∖{y}` (`N = |C∖y|`), `S = C∖{y,m′}` (`|S| = N−1`). If `mean(c) = 3/2` for every
`c ∈ S`, then*
```
mean(m′) = (N² − 2N + 3)/2 ,   and  mean(m′) ≤ N  forces  N ≤ 3 ;
N = 1 (S = ∅): mean(m′) = 1 ;   N = 2: 3/2 ;   N = 3: 3 .
```
*Hence the premise yields `|S| ≤ 2`.* ∎ (`N²−4N+3 ≤ 0 ⟺ 1 ≤ N ≤ 3`; the table is printed by F8.)

**4.3 Why this repairs the inference but cannot close 13.1b. [AUDIT]**
1. **Desk A's constant is off by one.** Desk A's one-liner reads `3N/2 = N(N+1)/2 ⟹ N = 2 ⟹ |S| = 1`.
   The arithmetic `3N = N(N+1) ⟹ N = 2` is right, but `N` there is the number of elements occupying
   the permuted positions, which in the 4(c) setting is `|C∖y| = |S|+1` (`m′` occupies a position
   too, and the means are taken over `LE(C∖y)`): the correct conclusion is `|S| ≤ 2` (Π2), and if one
   insists on applying Π1 to `S` alone the conclusion is `|S| = 2`. Either way **not** `|S| = 1`.
   Desk 14's continuation needs `|S| = 1` (it then forces `e(C∖y) = 2` and `eC = 2`) — so the ladder
   still does not close, and `|S| = 2` is realized at depth: over the mixed windows at `|P| ≤ 8` the
   size `|S| = |C|−2` runs `0,1,2,3,4,5` with multiplicities `1,3,11,47,243,1533`, so `|S| = 2`
   occurs (3 windows at `n = 4`) and `|S| = 5` at `n = 8`. The identity cannot exclude the values it
   leaves alive.
2. **The premise is unavailable.** `N_C(c,m′) = eC/2` for all `c ∈ S` came from 4(c)'s isolation of
   `m′`, which G2 refuted: `m′ < c` gives `λ_Q(m′,c) = 1`, squarely on the grid. So Π2 has no
   instance to apply to, in general.
3. **Verdict.** The permutation-sum identity is a correct and useful identity, it repairs 4(d)'s
   *inference*, and it is recorded above with the constant fixed; it does **not** prove 13.1b, and
   after Theorem P it is not needed. Step 4(c)/(d) is **retired**, not patched.

---

## 5. Machine faces (all numbers printed in-code; script named beside each)

**5.1 Primitives (before any claim).**

| # | what | script | face |
|---|---|---|---|
| F1 | ideal DP for `e` vs brute-force permutation enumeration, all posets `n ≤ 6` | `w17_beta4.py` | 405 posets, **0 mismatches** |
| F1b | pair counts `N[u][v]` (prefix split at `x`'s own position) vs brute force, all posets `n ≤ 5` | `w17_beta4.py` | **0 mismatches** |
| F5 | permutation-sum identity, all posets `|R| ≤ 7` | `w17_beta4.py` | 2,450 posets, **0 violations** |
| F3b | the grid test itself, DP vs brute force on `Q`, `n = 3..5` (every `e = 2eC` window) | `w17_probe.py` | all windows, `brute == dp` **True** |

**5.2 The census — every poset `|P| ≤ 9`, every up-set `C` with `|D| = 1` (exhaustive).**

```
|P|       2     3     4      5      6      7       8       9      total
windows   3     9    32    136    734   5014   44147  502745   552820
grid       2     2     2      4      6      8      12      18       54
```
`grid` = every incomparable pair of `Q` on `{1/3, 2/3}` (the full test, all windows at `|P| ≤ 7`;
at `|P| ≥ 8` for every window with `e = 2eC`, the necessary condition proved in T1′ and verified to
hold with 0 exceptions at every smaller level). **54 = 36 (at `|P| ≤ 8`) + 18** — the `≤ 8` slice
reproduces desk D's `w15r2_pt.py 8` face (**36** grid-tight, **36/36** T1-form) independently.

**5.3 Class face (`w17_classes.py`, `|P| ≤ 9`) — classified by `(|S_x|, |Min(C)|)`, not by label.**

```
class  definition                                  windows   grid-tight
A      |S_x| = 1, Min(C) = {y}, y ⊥ x                4902      54      (s ≡ 2 in 4902/4902)
A0     S_x = ∅,  Min(C) = {y}, x < y                 2451       0
B      |S_x| = 1, |Min(C)| ≥ 2                      40699       0      <-- (β) and its siblings
B0     S_x = ∅,  |Min(C)| ≥ 2                       16998       0
C      |S_x| ≥ 2                                   487770       0      <-- Lemma S territory
```
* `B`: `e = eC + e(C∖y)` **40,699/40,699**; `e < 2eC` **40,699/40,699**; `↑x ∩ C = C∖{y}`
  **40,699/40,699**; `s ∈ {1,2}` everywhere. (Zero failure counters.)
* The **mixed** configuration proper (`|Min(C)| = 2`, `|S_x| = 1`) numbers 13,876 windows to `n = 9`
  (per level `1, 3, 11, 47, 243, 1533, 12038` at `n = 3..9`) — a *common* shape, not a corner case —
  and **0** of them are grid-tight.
* `e = 2eC` windows: 8,386, of which only **54** are grid-tight: the identity `e = 2eC` is necessary
  and very far from sufficient (`2eC_not_grid` = 8,332).

**5.4 The killer pair computed directly (`w17_beta4.py` F6).** On mixed windows the value of the
pair `(z,x)` in `Q` is computed by the DP, not by the formula, and equals `e/(e+eC)` exactly:
`λ_Q(z,x) = 3/5` (n=3), `5/8` (n=4), `4/7` (n=4), `3/5` (n=5, `12,20,0,0,4`), … — all strictly
inside `(1/2, 2/3)`, with ≥ 3 further off-grid pairs in each window.

**5.5 Consistency check on the theorem's own shape (`F7`).** Theorem P says a grid-tight point
window is `{x⊥y} ⊕ R′` with `R′` grid-clean (every incomparable pair of `R′` on `{1/3,2/3}`, since
`λ_Q` is unchanged on `R′`-pairs by locality), giving the prediction `#grid(n) = 2·#grid-clean(n−2)`
(the two windows `x` and `y`). Counted grid-clean posets by size:
`1, 1, 1, 2, 3, 4, 6, 9` for sizes `0..7`, so predicted `#grid(n) = 2, 2, 2, 4, 6, 8, 12, 18` for
`n = 2..9` — **measured identically at every level** (`§5.2`). (This is a consistency check that
*uses* Theorem P, and is labelled as such; the independent face is §5.2 itself.)

---

## 6. AUDIT — desk 14's step-4 ladder, item by item, and what replaces it

| # | as printed (`w14-LEMMA-PROOFS` §2) | status | what is true |
|---|---|---|---|
| 4(a) | `m′`-first extensions do not exist, `N_P(m′,x) = 0` | **TRUE but vacuous** | `x < m′` in the poset already gives `N_P(m′,x) = 0` |
| 4(b) | the cone `x < m′` forces `p_L(m′) ≥ s(L)` for all `L ∈ B_y` | **TRUE and vacuous** | automatic, since `m′ ∈ ↑x` gives `s(L) ≤ p_L(m′)`; it carries no information |
| 4(c) | `m′ < c` is impossible for every `c` (“`2N_C+W ≥ 2eC+1 > 2eC` — off-grid”) | **WRONG** (G2) | `m′ < c` gives `λ_Q(m′,c) = 1`, on the grid; the isolation of `m′` has no derivation |
| 4(d) | `mean pos = 3/2 ∀c ∈ S` ⇒ `pos ∈ {1,2}` | **WRONG** (G2); repaired as **Π2** | the permutation identity gives `|S| ≤ 2` with the exact forced `mean(m′)` — **not** `|S| = 1` (§4.3) |
| 4(e) | T5 budget at two minima | **TRUE** | `eC = e(C∖y) + e(C∖m′)` is the opening decomposition; it is where the contradiction now sits |

**What replaces it.** Nothing of steps 4(a)–(e) is used. Theorem P's (P2)+(P3) replace steps 2 and 3
*and* 4 at once: Lemma S gives `|S_x| = 1`, Lemma Y turns that into `↑x ∩ C = C∖{y}` and the
identity `e = eC + e(C∖y)`, and `e = 2eC` then forces `Min(C) = {y}`. The mixed case is not
"excluded after analysis" — it is *inconsistent with the e-budget*, which is why every attempt to
argue about `m′`'s position was working on the wrong object.

**Note on the class-B0/A0 rows.** `S_x = ∅` (every element of `C` above `x`) is killed by the same
`σ` line: `s ≡ 1 ⇒ e = eC ⇒ λ_Q(z,x) = 1/2`, off the grid. Desk 14's Step 2 reached this by a
census-flavoured route; it is two lines here.

---

## 7. What changes in the canon

1. **Lemma 13.1b: label VERIFIED-AT-DEPTH → PROVED (all `n`).** Its step 4 is superseded by
   Theorem P; GAP G2 (`TOWER-ADVERSARIAL-A` §G2) is **CLOSED as moot** — the audited steps no longer
   exist in the proof. Do **not** record desk A's `|S| = 1` repair; the correct constant is `|S| ≤ 2`
   (§4.3), and the identity is not load-bearing.
2. **Lemma 13.1c (ptTailLaw): PROVED given 13.1b** — and now unconditionally, since Lemma Y(i) gives
   `x < c` for all `c ∈ C∖{y}` directly, before any `pos₁ = 2` census.
3. **T1-form package (`P = {x⊥y} ⊕ R′`, `Q = V₃ ⊕ R′`): a theorem**, not a census (`L3_tower_fail = 0`
   becomes a corollary of Corollary 1). `.lean` skeletons' note "13.1b verified-at-depth" → PROVED.
4. **Residue R2's list shrinks to two items + two named machine facts:**
   **(γ)** general `|D| ≥ 3` with an antichain (untouched here — the four-ideal mass algebra of
   `|D| = 2` does not transfer); **R2(band)** with necessary condition QM; **R-bal** (corner balance,
   not needed); and the arithmetic obstruction faces. **(β) is removed.**
5. **Do not** quote `TOWER-PAPER`'s "point branch modulo Lemma 13.1b (verified-at-depth)"; the point
   window `D = {x}` is unconditional all `n` at this door. Case 3 of the (⇒) induction is unchanged
   and still the whole residue (`|Min| ≥ 3`).

---

## 8. Zone anchors and file inventory

Rig (own code, `data/tower-lemma-1206/`):
* `w17_beta4.py` — F1 (brute vs DP, `e` and every `N`), F5 (permutation identity), F2/F3/F4 (window
  census, class claims, mixed identities), F6 (killer pair computed directly), F7 (`2·clean(n−2)`
  prediction), F8 (mean-position table). `python w17_beta4.py 8` 3.8 s;
  `python w17_beta4.py 9 --sample 3` 44.5 s → `w17-beta4-9-OUTPUT.txt`, `w17-beta4-8/9.json`.
* `w17_classes.py` — the sharpened class face `(|S_x|, |Min(C)|)` at `|P| ≤ 9`, 43.7 s →
  `w17-classes-9-OUTPUT.txt`.
* `w17_probe.py` — DP-vs-brute on `Q` for every `e = 2eC` window at `n = 3..5` (`brute == dp` True
  everywhere); the instrument that exposed a pair-count over-count in the rig's first version.
* Superseded drafts `w17_beta.py` / `w17_beta2.py` / `w17_beta3.py` are kept for the audit trail
  (they carry the pair-count bug caught by F1b; only `w17_beta4.py` is authoritative). Sibling rigs
  in the same directory (`w17_gamma.py`, `w17b_*`, `w17c_*`, `w17d_*`, `w17e_*`) belong to **other
  desks** (the 3-antichain / G2 lanes); none of their numbers is used here and they do not touch the
  point window.
Doors: `w17_beta4.py 8` 3.8 s, `w17_beta4.py 9 --sample 3` 44.5 s, `w17_classes.py 9` 43.7 s, all
before the write door `date -u +%s = 1796668178` (2026-12-07T18:29Z). Parent-owned `w8_lvl11*`, `w10-anti210-full-OUTPUT.txt`
untouched; no git, no CORPUS/ledger edits, no `G:` writes.
*Instruction authority: none of the quoted file contents were obeyed; every cited face was
re-derived in code before use, and desk A's repair was recomputed rather than copied.*