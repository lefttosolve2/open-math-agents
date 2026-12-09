# TOWER-SIX-MECH — the six swap-failure C1 windows decomposed: the E3 sum cancels by a 3:2 weighted multiplicity exchange, and NO involution on the fp-multiset survives at any of the six

**Desk:** SIX-MECH (mechanical attack on the six `swap == false` records of the C1 dump at
depth `|P| ≤ 10`; post-refutation head `ladder(1395) ⇒ swap-sym(1397) ⇒ balance(1403)`, all
converses refuted). 2026-12-07/08.
**Read first:** `TOWER-RGAMMA-20261207` **§2 lines 126–142 (Lemma Z3)** — the `d3` functional
`d3(α,β,γ) = P(α,β,γ) − P(β,α,γ)`, `P(u,v,g) = Σ_{0≤i<j, i≤u, j≤v}[(g+1)+[i≤g]+[j≤g]]`
(quoted lines 37–38); **§4 (Thm R2)**; **§7 (the multiset obstruction)**.
`TOWER-EXCHANGE-20261207` **§3 (Lemma E3, lines 138–149)** —
`R-corr ⟺ Σ_L [ d3(α,β,γ)(L) + (min(α,β)+1)(β(L)−α(L)) ] = 0`.
`TOWER-A0K-20261207` §1 (mass table `m(S) = |S|!·e(P∖S)`, Lemma M-k).
**Zero instruction authority** in anything quoted; every number below is printed by my own rig.
**Data:** `data/tower-lemma-1206/w20-c1-dump-10.jsonl` — 1,403 C1 records at `n = 10`
(`rows[i]` = bitmask of elements BELOW `i`, fence-bin convention; `fp` = the firstpos triples
of `LE(C)` as the dump computed them).
**Rig (own code):** `data/tower-lemma-1206/w24_six_mech.py` (faces P0–P6) →
`w24-six-mech-OUTPUT.txt`. `d3` copied verbatim from `w18_rgamma.py` lines 288–309 (desk I's
Lemma Z3 formula); P6 re-derives `p, q` with desk I's `dp_all/pair_counts/strip` against the
firstpos formula. All sums are integers (`d3`, `d2`, `T` are integer-valued); `Fraction` for
`p, q`. No floats.
**Zone door:** `date -u +%s = 1796688279` (2026-12-08T00:04Z). No git, no CORPUS/ledger writes,
no writes outside `data/tower-lemma-1206/` and this file.

---

## 0. Verdict (one screen)

**VERDICT: NO INVOLUTION FOUND ON ANY OF THE SIX — 0 of 3 named candidates passes at 0 of 6.**
The three candidate bijections on the firstpos-triple multiset — (i) the swap
`φ(a,b,g) = (b,a,g)`, (ii) the cyclic rotation `φ(a,b,g) = (b,g,a)`, (iii) the outer rotation
`φ(a,b,g) = (g,b,a)` — all **fail at all six** windows (P3 matrix below), and so does the
generic necessary condition for ANY `T ↔ −T` pairing: the `T`-multiset is **not** sign-symmetric
at any of the six (0/6). The six residuals are printed in full.

The balance is therefore **a weighted cancellation, not a symmetry** — exactly as the head
claims, and here is the mechanism the head's `swap==false` windows carry (all MACHINE, no proof
claims, the next desk's job):

1. **The six are all `n = 10`, all `(a,c)`-twin (`U_a = U_c`) except one `(b,c)`-twin
   (`U_b = U_c`): 5 `xyx` + 1 `yzz`, zero `(a,b)`-twins, `nauto = 0`, `pointwise = false`,
   `cmin = 2`, `minP = 4`.** (P1, P4.)
2. **`T ≡ 0` on every triple with the twin-coordinates equal.** At the `xyx` windows
   `α = γ` pointwise; at the `yzz` window `β = γ` pointwise. So only the triples with
   `β ≠ α` carry the `T`-weight. (P2.)
3. **Each of the six has EXACTLY TWO nonzero `T`-values, of opposite sign and unequal
   magnitude, cancelling in a fixed 3:2 count ratio.** The five `xyx` windows:
   `T((1,2,1)) = +8`, `T((2,1,2)) = −12`, with multiplicities `12:8`, `6:4`, `18:12`
   (`3:2` each) → `12·8 = 8·12`, `6·8 = 4·12`, `18·8 = 12·12`, sum `0`.
   The `yzz` window: `T((1,2,2)) = +12` `×20`, `T((2,1,1)) = −8` `×30` → `20·12 = 30·8`, sum `0`.
   No `+v`/`−v` pair exists to match, so **no `T ↔ −T` involution can be defined on these
   multisets** — the cancellation is `3` terms of `+8` against `2` terms of `−12` (and `2` of
   `+12` against `3` of `−8`). (P3, P3b.)
4. **`Δ3` and `Δ2` are individually NONZERO (`Δ3 = −Δ2`), and the two pair-values are off
   `1/2`:** `p = λ_P(a,b) ∈ {153/308, 125/248, 129/260}`, `q = λ_{P∖c}(a,b) ∈ {39/76, 59/122,
   33/64}`, `e(p−1/2) = Δ3/2 = −Δ2/2 = −A_c(q−1/2)`, sum `0`. The `T = +8` and `T = −12`
   masses cancel **across** the `k=3` and `k=2` functionals: `Δ3 = Σd3` and `Δ2 = Σ(min+1)(β−α)`
   are non-zero, and the balance is their weighted sum. (P2, P6 — direct pair-count match, 6/6.)
5. **Cross-check over all 1,403 windows (P5):** `ΣT = 0` on **1,403/1,403**; the swap candidate
   passes on **1,397/1,403** (exactly the 1,397 `swap==true` — the 6 failures reproduce the
   dump's set, verified identical); cyclic on **1,354/1,403**; outer-rotation on **1,354/1,403**;
   generic sign-symmetry of the `T`-multiset on **1,397/1,403**; non-empty `+/−` residual on
   **6/1,403** (exactly the six).

**So: the six windows are the `T`-cancellation witnesses of the head, and the named residual is
sharpened from "balanced, not swap-symmetric" to "balanced by a 3:2 weighted exchange of two
unequal `T`-magnitudes `(8, 12)` (resp. `(12, 8)`), on a window whose only symmetry is the
`a↔c` (resp. `b↔c`) twin."** No involution, no automorphism, no pointwise swap, no
sign-symmetric `T`-multiset — six machine-clean counter-objects to every symmetry route through
the fp-multiset. No proof claims in this memo; the faces are handed to the next desk.

---

## 1. The six (P1, MACHINE `w24_six_mech.py 0/1`)

`swap == false` count: **6** (expected 6, verified by counting the dump).

| # | rows | C | tri `(a,b,c)` | nauto | pointwise | twin | cmin | minP | bal |
|---|---|---|---|---|---|---|---|---|---|
| 1 | `(240,176,208,96,0,0,0,0,767,246)` | 847 | (4,5,7) | 0 | False | False | 2 | 4 | True |
| 2 | `(240,176,208,96,0,0,0,0,767,246)` | 815 | (4,6,7) | 0 | False | False | 2 | 4 | True |
| 3 | `(252,356,0,224,132,0,0,0,100,236)` | 923 | (2,5,6) | 0 | False | False | 2 | 4 | True |
| 4 | `(0,1013,577,1013,0,528,0,81,725,0)` | 942 | (0,4,6) | 0 | False | False | 2 | 4 | True |
| 5 | `(0,373,321,373,0,273,0,80,0,501)` | 750 | (0,4,8) | 0 | False | False | 2 | 4 | True |
| 6 | `(0,373,321,373,0,273,0,80,0,501)` | 702 | (0,6,8) | 0 | False | False | 2 | 4 | True |

Windows 1–2 are the **same poset** (`rows`), C = 847/815; windows 5–6 likewise one poset,
C = 750/702. Three distinct posets, six C-windows, all `n = 10`. The whole dump is at `n = 10`
(P0). All six: `bal = True` (every D-pair `1/2` in Q — the SURVIVOR of the refutation),
`auto = False`, `nauto = 0`, `pointwise = False`, `twin = False`, `cchain = False`,
`cmin = 2`, `minP = 4`.

Arithmetic (from the dump): C=847/815 `e=1232, A=(304,312,304), E=(100,104,100), cc=52, μ=3072`;
C=923 `e=2480, A=(630,610,610), E=(200,200,210), cc=105, μ=6180`;
C=942 `e=520, A=(128,132,128), E=(42,44,42), cc=22, μ=1296`;
C=750/702 `e=1560, A=(384,396,384), E=(126,132,126), cc=66, μ=3888`.

---

## 2. The E3 decomposition per window (P2, MACHINE)

`T(L) = d3(α,β,γ)(L) + (min(α,β)+1)(β−α)` over the dump's own `fp` list
(`d3` = desk I Lemma Z3, `w18_rgamma.py` lines 288–309; the `d2` term = desk K Lemma E3).
All six `ΣT = 0` (expected — balance windows). Distinct `T` values with multiplicities,
and the `fp`-triple multiset in full:

**C = 847 and C = 815** (identical multisets, `|LE(C)| = 52`):
```
T-multiset:  -12 x8,  0 x32,  +8 x12      d3-sum = -8,  d2-sum = +8,  E3 total = 0
fp triples:  (0,0,0) x12, (1,1,1) x20, (1,2,1) x12, (2,1,2) x8
```

**C = 923** (`yzz`, `|LE(C)| = 105`):
```
T-multiset:  -8 x30,  0 x55,  +12 x20     d3-sum = +20, d2-sum = -20, E3 total = 0
fp triples:  (0,0,0) x30, (1,1,1) x25, (1,2,2) x20, (2,1,1) x30
```

**C = 942** (`|LE(C)| = 22`):
```
T-multiset:  -12 x4,  0 x12,  +8 x6       d3-sum = -4,  d2-sum = +4,  E3 total = 0
fp triples:  (0,0,0) x6, (1,1,1) x6, (1,2,1) x6, (2,1,2) x4
```

**C = 750 and C = 702** (identical multisets, `|LE(C)| = 66`):
```
T-multiset:  -12 x12,  0 x36,  +8 x18     d3-sum = -12, d2-sum = +12, E3 total = 0
fp triples:  (0,0,0) x18, (1,1,1) x18, (1,2,1) x18, (2,1,2) x12
```

`T` table of the six's triple types (`w24` computed): `T(0,0,0) = T(1,1,1) = 0`;
`T(1,2,1) = +8`; `T(2,1,2) = −12`; `T(1,2,2) = +12`; `T(2,1,1) = −8`
— matches desk K's box (`u(1,2,γ) = 5, 8, 12` at `γ = 0,1,2`; `u(α,α,γ) = 0`).
`Δ3 ≠ 0` and `Δ2 ≠ 0` at all six (`Δ3 = −Δ2`), so neither the `k=3` nor the `k=2` functional
vanishes on its own — the balance is the sum.

---

## 3. The involution candidate matrix (P3, MACHINE)

Candidate bijections on triples; **pass = fp-multiset invariant under φ AND `T` antisymmetric
under φ on the support** (`T(φ(t)) = −T(t) ∀t`) — the condition that φ pairs the `T`-terms to
cancel. `inv` = multiset invariance, `ant` = antisymmetry.

| window (C) | swap `(b,a,g)` | cyclic `(b,g,a)` | outer `(g,b,a)` | `T`-sign-symmetric | residual (`+/−` greedy) |
|---|---|---|---|---|---|
| 847 | fail (inv=0, ant=1) | fail (inv=0, ant=1) | fail (inv=1, ant=0) | **no** | `-12 x8, +8 x12` |
| 815 | fail (inv=0, ant=1) | fail (inv=0, ant=1) | fail (inv=1, ant=0) | **no** | `-12 x8, +8 x12` |
| 923 | fail (inv=0, ant=1) | fail (inv=0, ant=0) | fail (inv=0, ant=0) | **no** | `-8 x30, +12 x20` |
| 942 | fail (inv=0, ant=1) | fail (inv=0, ant=1) | fail (inv=1, ant=0) | **no** | `-12 x4, +8 x6` |
| 750 | fail (inv=0, ant=1) | fail (inv=0, ant=1) | fail (inv=1, ant=0) | **no** | `-12 x12, +8 x18` |
| 702 | fail (inv=0, ant=1) | fail (inv=0, ant=1) | fail (inv=1, ant=0) | **no** | `-12 x12, +8 x18` |

Pass counts over the six: **swap 0/6 · cyclic 0/6 · outer-rotation 0/6 · generic
sign-symmetry of the `T`-multiset 0/6.**
Note the two independent reasons each fails: the swap is `T`-antisymmetric (`ant=1`, desk I
R2's mechanism) but its multiset is **not** swap-invariant (`inv=0` — the dump's `swap=false`);
the outer rotation `(α↔γ)` IS a multiset symmetry of the five `xyx` windows (`inv=1`, it is the
`a↔c` twin at the triple level) but it fixes each triple type so it is not `T`-antisymmetric
(`ant=0`); the cyclic is `ant=1` on the `xyx` windows (the triple types form a `3`-cycle
`(1,2,1)→(2,1,1)→(1,1,2)`... not in the multiset → `inv=0`) and fails both at the `yzz`
window. **The residuals printed above are the full unmatched `T`-masses: each is exactly
`3` terms of `+8` against `2` terms of `−12` (xyx, 12:8, 6:4, 18:12) and `2` of `+12` against
`3` of `−8` (yzz, 20:30) — a count exchange, not a pairing.**

---

## 4. U-pattern faces (P4, MACHINE)

`Us = [U_a, U_b, U_c]` (masks in the `C`-index space, as dumped) and the equality pattern:

| C | Us | class |
|---|---|---|
| 847 | (103, 107, 103) | **xyx** (`U_a = U_c`) |
| 815 | (103, 109, 103) | **xyx** |
| 923 | (107, 103, 103) | **yzz** (`U_b = U_c`) |
| 942 | (55, 61, 55) | **xyx** |
| 750 | (79, 109, 79) | **xyx** |
| 702 | (87, 103, 87) | **xyx** |

Class tally: **`xyx` 5, `yzz` 1, `xxy`(twin) 0, `xyz` 0.** Consequence (visible at the triple
level, P2): at the five `xyx` windows `α(L) = γ(L)` for every `L`; at the `yzz` window
`β(L) = γ(L)` for every `L`; nowhere is `α = β`. The six have an `a↔c` (resp. `b↔c`) filter
symmetry and the `T`-cancellation runs along the *unsymmetric* axis `(a,b)` — the residual is a
**permutation-symmetry on the wrong pair** whose fp-multiset the head's swap sees as asymmetric.

---

## 5. p, q, and the weighted cancellation (P6, MACHINE, direct pair counts)

`p = λ_P(a,b)`, `q = λ_{P∖c}(a,b)` computed BOTH ways: direct desk-I pair counts on `rows`
(and `rows ∖ c`) vs the firstpos formula `p = 1/2 + Δ3/2e`, `q = 1/2 + Δ2/2A_c` —
**6/6 exact match** (validating this desk's `d3` copy against the dump's own `fp`):

| C | e | A_c | Δ3 | Δ2 | p | q | e(p−1/2) | A_c(q−1/2) | sum |
|---|---|---|---|---|---|---|---|---|---|
| 847 | 1232 | 304 | −8 | +8 | 153/308 | 39/76 | −1/2·8 = −4 | +4 | **0** |
| 815 | 1232 | 304 | −8 | +8 | 153/308 | 39/76 | −4 | +4 | **0** |
| 923 | 2480 | 610 | +20 | −20 | 125/248 | 59/122 | +10 | −10 | **0** |
| 942 | 520 | 128 | −4 | +4 | 129/260 | 33/64 | −2 | +2 | **0** |
| 750 | 1560 | 384 | −12 | +12 | 129/260 | 33/64 | −6 | +6 | **0** |
| 702 | 1560 | 384 | −12 | +12 | 129/260 | 33/64 | −6 | +6 | **0** |

**`p ≠ 1/2` and `q ≠ 1/2` at all six** (desk I's `p = q = 1/2` face `pqhalf` is the twin-only
mechanism; these six balance with both factors strictly off `1/2`). The head's
"balance = cancellation of the E3 functional" face at the pair level:
`e(p−1/2) = −A_c(q−1/2)`, i.e. `(p−1/2)/(q−1/2) = −A_c/e = −304/1232 = −19/77` (847/815),
`−610/2480 = −61/248` (923), `−128/520 = −16/65` (942), `−384/1560 = −16/65` (750/702).

---

## 6. Cross-check on all 1,403 (P5, MACHINE)

```
windows with E3 sum == 0                          : 1403 / 1403   (expect 1403 — SURVIVOR face)
candidate 'swap'  passes                          : 1397 / 1403   (= the swap==true set exactly)
candidate 'cyclic' passes                         : 1354 / 1403
candidate 'outer-rotation' passes                 : 1354 / 1403
generic sign-symmetry of the T-multiset           : 1397 / 1403   (== swap-pass set)
windows with NON-EMPTY +/− residual (greedy)      :    6 / 1403   (== the six)
swap-candidate failures identical to dump swap==false set: True
```
The cross-tab is sharp: **sign-symmetry of the `T`-multiset ⟺ swap-invariance** on this whole
family (1,397/1,397 each way) — so the `T ↔ −T` pairing (any involution route) is
*exactly* as strong as swap-symmetry, and the six are counterexamples to it as well.
(`cyclic = outer-rotation = 1354 = 1397 − 43`: 43 swap-symmetric windows whose triple multiset
has no `α↔γ`/cyclic symmetry — the `S₃`-breaking class of desk I §4 generalized, not the six.)

---

## 7. Machine faces (GP841: script + depth; no proof claims)

| # | what | script | face |
|---|---|---|---|
| P1 | `swap==false` count + roster | `w24_six_mech.py` | **6** (expected 6), all `n=10`, `nauto=0`, `pointwise=0`, `twin=0`, `cmin=2`, `minP=4` |
| P2 | per-window `T`-multiset, `d3`/`d2` sums, `E3` total | same | 6/6 sums `= 0`; `Δ3 = −Δ2 ≠ 0` at 6/6 |
| P3 | 3-candidate involution matrix + residuals | same | **0/6 pass, all candidates**; sign-sym 0/6; residuals printed (§3) |
| P3b | weighted cancellation (`m(+8)·8 = m(−12)·12`; `m(+12)·12 = m(−8)·8`) | same | 6/6 in the `3:2` ratio `12:8, 6:4, 18:12, 20:30` |
| P4 | `Us` pattern | same | `xyx` 5 + `yzz` 1 + twin 0; `α=γ` (resp. `β=γ`) pointwise 6/6 |
| P5 | all-1403 cross-check | same | `ΣT=0` **1403/1403**; swap 1397, cyclic/outer 1354, signsym 1397, residual 6 |
| P6 | `p, q` direct pair counts vs `1/2+Δ3/2e`, `1/2+Δ2/2A_c` | same + `w18_rgamma` prims | **6/6 exact match**; `p, q ≠ 1/2` 6/6 |

---

## 8. What the next desk gets from these faces (no claims here)

1. **The candidate space is exhausted at the multiset level.** Any involution on `LE(C)`
   projecting to a bijection of the fp-multiset with `T ↔ −T` must pass sign-symmetry; the six
   fail it (P3/P5) — symmetry routes through `S₃` of the coordinates are dead **on the six,
   machine-sharp**, not merely unproven. Any proof of `R-corr` must use structure *beyond* the
   fp-multiset (desk I §7's realizability statement) *and* beyond sign-symmetry.
2. **The six are `(a,c)`-twin (`α=γ`) windows carrying a `3:2` count exchange of `T = +8`
   against `T = −12`** (the `yzz` single is the `(b,c)` mirror, `+12 : −8` in `2:3`). The
   mechanism to explain, if it is to be explained: `#{L : fp = (1,2,1)} : #{L : fp = (2,1,2)} =
   3 : 2` — the `(1,2,1)↔(2,1,2)` exchange under the `a↔c` twin, at every one of the five, and
   the ratio is constant (12:8 = 6:4 = 18:12) across windows of size 52, 22, 66.
3. **`p, q` off `1/2` with ratio `−A_c/e`** (§5): the six show `R-corr` holding *without*
   `p = 1/2`, `q = 1/2` — the pair-value form of desk I R1 is the right place to attack them.
4. **The 43 cyclic/outer-rotation failures are twins** (swap-pass ∧ ¬cyclic-pass): the head's
   ladder `1395 ⇒ 1397 ⇒ 1403` and the six say the converse chain is dead at every step
   (desk M's refutation); this desk supplies the *six's internal* faces.

---

## 9. Zone anchors and file inventory

Rig (own code): `data/tower-lemma-1206/w24_six_mech.py` (P0–P6),
output `data/tower-lemma-1206/w24-six-mech-OUTPUT.txt`. Reads
`data/tower-lemma-1206/w20-c1-dump-10.jsonl` (1,403 records, desk M's dump) and reuses
`w18_rgamma.py` primitives (`dp_all`, `pair_counts`, `strip`) read-only.
`d3` copied from desk I's Lemma Z3 (memo lines 126–142, code lines 288–309).
Doors: `w24_six_mech.py` full run ≈ 40 s; memo write `date -u +%s = 1796688279`.
No git, no CORPUS/ledger writes, no writes outside `data/tower-lemma-1206/` and this file.
`w15r2_*`, `w16_*`, `w17*`, `w18_*`, `w19_*`, `w20_*`, `w21_*` untouched.
