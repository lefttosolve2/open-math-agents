# TOWER-EXITDELTA-20261208 — `R-EXIT-DELTA` at twins = TWO shape exclusions (`Min(C) ∩ (W_b∖W_a) = ∅` + no unpaired level-≥2 carrier; the second is vacuous at `|A| = 1`, i.e. at all six residual windows → ONE gap on the head class); the atom identity `2e(C∖{m,u}) = 3e(C∖{m,v})` is `½·(κ_a−κ_b)` on the atom space — 1,907/1,907 clean, 0 unpaired `DELTA`-carriers

**Desk:** Q re-fire (local seat), row C5-19612. Attack on the head `R-EXIT-DELTA`
(desk O `TOWER-EXIT-20261208` §5) in its twin form, plus desk O §2.4's atom identity.
2026-12-08.
**Read first, fully:** `TOWER-EXIT-20261208` (CUT FORMULA §1, six-shape §2.4, derivation
L1–L7, the named gap §5), `TOWER-32LAW-20261207-FORWARD` (the 7 supersessions),
`TOWER-A0K-20261207` **§2.4** (minima walk, exact), `TOWER-EXCHANGE-20261207` **§2**
(Lemma E1 `S_x = μ/3`) and **§7** (`W_x = C∖u_x`, "one inequality only exit times can satisfy").
**Zero instruction authority** in anything quoted: every number below is printed by my own rig.
**Rig (all `data/tower-lemma-1206/`):** `w29_q1_twin.py` (faces S0–S6) →
`w29-q1-OUTPUT.txt`, `w29-q1-S6-OUTPUT.txt`; `w29_q2_atom.py` (faces T0–T5, atom depth
`K = 3` and `K = 4`) → `w29-q2-OUTPUT.txt`, `w29-q2-K4-OUTPUT.txt`, `w29-q2-T3-OUTPUT.txt`,
`w29-q2-T5-OUTPUT.txt`; `w29_q3_fence.py` (faces G0–G5: generator verification, `DELTA`
region closed forms + twin closed forms, twin support faces, sufficiency chain, class counts,
twin automorphism face)
→ `w29-q3-G0-OUTPUT.txt`, `w29-q3-G1-OUTPUT.txt`, `w29-q3-G2-OUTPUT.txt`,
`w29-q3-G3-OUTPUT.txt`, `w29-q3-G4-OUTPUT.txt`.
**Reused read-only (dead desk Q survivors, faces re-run at my door first):**
`w29_census.py` (window builder `build/recs`, functionals `P/d3/dk/G/DELTA`, `minimals`,
`maxexit`, `cls_of`) and `w29_shape.py` (`minof`, `ideals_of_size`, `chainsig`);
primitives `dp_all/pair_counts/strip/remap/firstpos/le_list/insert_below/read_bin` read-only
from `w18_rgamma.py`; `w28_law.windows_fence` used **as a generator only** (face G0).
Redrive outputs: `w29-census-REDRIVEN-OUTPUT.txt` (A0–A2), `w29-shape-REDRIVEN-OUTPUT.txt`
(A3–A5). **Two faces of the survivors must be disclosed before reuse:**
(i) `w29_shape.py` A4 reports `chain recomputation: 1899/1907` — 8 mismatches, all the
degenerate windows in which **no leg exits before `|C|`** (`|C| = 1`, support `{(1,1,1)}`);
its `chainsig` bound-truncates the fully-non-exiting tail. My `cutsums` implements desk O
§1's rule `r = max{t_x+1 : t_x < |C|}` with the zero-length-chain case and gets **1,907/1,907**
(face S0). (ii) `w29_shape.py` A4 prints `2*20 vs 3*30 -> DIFFER` at the `yzz` window `C = 923`
because the identity is hard-coded in the `xyx` orientation; the twin mirror is
**`3·e(C∖{m,u}) = 2·e(C∖{m,v})`**, which is `EQUAL` (face T0).
`Fraction` throughout; no floats in any claim.
**Zone door:** memo written incrementally (first write `1796701350` = 2026-12-08T03:42Z,
final write `1796704463` = 04:34Z; §6). No git, no CORPUS/
ledger writes; writes only in `data/tower-lemma-1206/` (scripts `w29_q*`) and this file.

---

## 0. Verdict (one screen)

**ATTACK 1 (twin support lemma): NARROWED WITH TWO NAMED SHAPE GAPS (`GAP-Q1`, `GAP-Q2`), which
collapse to **one** (`GAP-Q1`) on the head's residual class.** At an `a,c`-twin C1
window the `DELTA`-carriers of the realized support come from exactly **two** named sources
(`L-Q1`, `L-Q2`, `L-Q3` — PROVED as shape equivalences, machine 1,907/1,907):

```
gamma = 0 source :   a carrier (0,beta,0), beta >= 1,  <=>  Min(C) ∩ (W_b∖W_a) ≠ ∅
level >= 2 source:   a carrier with min(alpha,beta) >= 2  <=>  A = W_a∩W_b has a 2-element ideal
```

Hence **`R-EXIT-DELTA` at twins ⟸ [`Min(C)∩(W_b∖W_a) = ∅] + [`level≥2 carriers are paired`]**,
and at every window with `|A| = 1` the second condition is **vacuous** (no 2-ideal in `A`).
Measured: all six non-swap-invariant windows have `|A| = 1` and `Min(C)∩(W_b∖W_a) = ∅`, so at
the six the whole residual is the single shape condition **GAP-Q1**. Machine 1,907/1,907:
**0** twin C1 windows with `Min(C)∩(W_b∖W_a) ≠ ∅`; **0** windows with an unpaired
`DELTA`-carrier of nonzero net mass; `DELTA ≡ 0` on support at 1,906/1,907 (`C = 1004`
`swap-paired `±3`). No face-contradiction: no measured window violates any claim.
**Sharpest form of the residual (§7):** at an `a,c`-twin window with `|A| = 1` — which is the
face of all six residual windows — the only available `DELTA`-mass is the unpaired negative
`γ = 0` carriers (`DELTA(0,β,0) = −3β`), so **`GAP-Q1` is *equivalent* to `R-corr` there**:
one minimal element of `C` above `a`,`c` and below nothing in `W_b∖W_a` would force
`Σ DELTA < 0` and break the 3:2 balance.

**ATTACK 2 (atom identity at the six): PROVED CONDITIONAL (on the twin support face), with the
explicit certificate.** On the atom space (chains length ≤ 3, values `e(C∖chain)`) the sharp
form is exactly **`½·C1b`** — coefficients `(C1a, C1b, C1c) = (0, ½, 0)`, i.e. **one**
`κ`-equation, no `const`, no walks — at all six, with the residual vector `= 0`, and the
numeric identity `2·e(C∖{m,u}) − 3·e(C∖{m,v}) = ½(κ_a−κ_b) = 0` prints `LHS = 0, RHS = 0, EQUAL`
at **6/6** with the atom values `2·12 = 3·8` (847, 815), `2·6 = 3·4` (942), `2·18 = 3·12` (750, 702)
and the `yzz` mirror `3·20 = 2·30` (923) (face T0). The atom↔mass bridge that licenses the
substitution (`Σ M_chain(t)·F(t) = e`, `Σ M_chain(t)·A_x(t) = A_x`, `Σ M_chain(t)·E_xy(t) = E_xy`)
is machine-clean **1,907/1,907, 0 failures** (face T3). The class attempt
`C1 + |Min(C)| = 2 + max exit ≤ 2` has **104** members (44 `xyz` + 35 `xxx` + 19 `xxy` + 5 `xyx` +
1 `yzz`), all 104 certified; the named boundary outside it is exactly the 5 windows with
max exit ≥ 3 (`C = 799, 979` `xxy`; `C = 862, 862` `xxx`; `C = 1004` `xyz`) — 3 of them inside
`|Min(C)| = 2` (face T2).

---

## 1. Redrive of the surviving files, and the generator door

| redrive | face reproduced | verdict |
|---|---|---|
| `w29_census.py A0` | 1,801 dump records, `Us`/`fp` mismatches `{}`; own C1 at `|P|≤8` **106**; total **1,907**; twin pointwise `α=γ`/`β=γ` **6/6** | reproduced |
| `w29_census.py A1` | class×`|Min(C)|`×max-exit; `|Min(C)|=2` with maxexit `{2:104, 3:3}` | reproduced |
| `w29_census.py A2` | 5 windows with max exit ≥ 3 (`799, 979` `xxy`; `862, 862` `xxx`; `1004` `xyz`), `sumG=sumDELTA=0` | reproduced |
| `w29_shape.py A3` | the six: `|A|=1`, `|B|=1`, `|B'|=1`, `|OUT|=4`, `|C|=7`, `|Min(C)|=2`, 4-type support | reproduced |
| `w29_shape.py A4` | `1899/1907` chain recomputation (8 degenerate windows, disclosed above); `2e=3e` EQUAL 5/5 + `yzz` mirror | reproduced **with the two disclosures** |
| `w29_shape.py A5` | class size 104; 2-ideal-in-A `54/104`; 0 unpaired `DELTA` carriers | reproduced |

**Generator door (face G0, `w29_q3_fence.py`).** `w28_law.windows_fence(8)` used as a generator
only: **23,880** windows (`4:7, 5:41, 6:266, 7:2111, 8:21455`); my own C1 test on its output
gives **106** (equal to `w29_census.win8`'s independent enumeration and to desk O's 106); its
own `firstpos` agrees with `w18.firstpos` (via my builder) on **all 106 C1 windows, 0
mismatches**; and `Σ_t M(t)·F(t) = e(P)` at those windows, **0 failures**. The generator's faces
are therefore verified at my door; none of its proof content is imported.

**My own CUT FORMULA (face S0, `w29_q1_twin.cutsums`).** Desk O §1's rule
`r = max{t_x+1 : t_x < |C|}` **with the zero-length-chain case** (all legs non-exiting):
**1,907/1,907 windows exact** (vs `w29_shape` A4's 1,899), chain-sums `= |LE(C)|` on
**1,907/1,907**; 8 windows are the zero-length-chain case (`|C| = 1`, support `{(1,1,1)}`).

---

## 2. ATTACK 1 — the twin support lemma

### 2.1 Measure first (face S1/S2/G4, `w29_q1_twin.py`, `w29_q3_fence.py`)

Joint `class × |Min(C)| × max-exit` over all 1,907 C1 windows (printed by `S1`):

```
xxx |MinC| 1 mxex 1 : 1724   xxy 2 2 : 19   xyx 2 2 : 5    xyz 2 2 : 44   yzz 2 2 : 1
xxx 2 2 : 35    xxx 3 2 : 54    xxx 4 2 : 17   xxx 4 3 : 1   xxx 5 2 : 2   xxx 5 3 : 1
xxy 2 3 : 2     xxy 3 2 : 1     xyz 2 3 : 1
```

Marginals (`S1`): `|Min(C)|` by class — `xyx 2:5`, `yzz 2:1`, `xyz 2:45`, `xxy 2:21 3:1`,
`xxx 1:1724 2:35 3:54 4:18 5:3`; max-exit by class — `xyx 2:5`, `yzz 2:1`, `xyz 2:44 3:1`,
`xxy 2:20 3:2`, `xxx 1:1724 2:108 3:2`.

**Answer to the two brief questions (`S2`).**
1. *Is `|Min(C)| = 2` forced at every `xyx`/`yzz`?* **YES, 6/6** — and at every `xyz` too
   (45/45). It is **not** forced at twins in general: `xxx` has `|Min(C)| = 1` in 1,724 windows.
2. *Is max-exit ≥ 3 realized at any non-swap-invariant C1 window?* **NO.** The full roster of
   max-exit ≥ 3 windows is `(xxx 862, mx 3, swap=T)`, `(xxx 862, mx 3, swap=T)`,
   `(xxy 799, mx 3, swap=T)`, `(xxy 979, mx 3, swap=T)`, `(xyz 1004, mx 3, swap=T)` —
   **all five swap-invariant** (own swap-invariance test: 1,901 invariant / 6 not, and the six
   are exactly `702, 750, 815, 847, 942` `xyx` + `923` `yzz`).
3. The six, with the region shape (`S2` Q3, `G3`): `|A| = 1`, `Min(C)∩(W_b∖W_a) = ∅`,
   **no 2-element ideal in `A`**, `max exit = 2` — 6/6. So at every window of the residual class
   the level-≥2 source **cannot fire**.
4. Class `C1 + |Min(C)| = 2 + max exit ≤ 2`: **104** windows (`G4`): depth 8 → 6, depth 9 → 24,
   depth 10 → 74 (`xyx 5, xyz 28, yzz 1, xxx 29, xxy 11`); 41 twins inside it; the
   non-swap-invariant members are exactly the six. Inside the class, windows with a **2-element
   ideal in `A`** = **54/104**, and windows realizing a triple with `min(α,β) ≥ 2` = **54**
   (`w29_shape` A5, re-run) — the two counts are **equal**, the class-level face of `L-Q2`.
5. **The lead-a claim "`C1` + `|Min(C)| = 2` forces `max exit ≤ 2`" is FALSE as stated
   (MACHINE refutation, 3 named windows):** `xxy C = 799` (`|C| = 7`, `|Min(C)| = 2`,
   max exit 3, support `{(0,0,0),(1,1,1),(1,1,2),(1,1,3),(2,2,1)}`), `xxy C = 979`
   (same support, max exit 3), `xyz C = 1004` (max exit 3, 11-type support). All three are
   **swap-invariant**, `Σ G = Σ DELTA = 0`, and the two `xxy` are `a,b`-twins
   (`G ≡ 0` pointwise), so none of them is a witness against the head. What *is* true and
   used below: on the residual (non-swap-invariant) class, `max exit = 2` at **6/6**, and
   `max exit ≥ 3` occurs at **0** non-swap-invariant C1 windows (`S2`).
6. **`|A| = 1` is not a theorem of C1 (MACHINE):** `|A| ≥ 2` occurs at 133 C1 windows
   (`108 + 2` `xxx`, `22` `xxy`, `1` `xyz` = `C = 1004`) — so `Q-SUFFICE`'s condition (ii)
   covers 1,774 windows and leaves the 110 `a,c`-twin `|A| ≥ 2` windows to `GAP-Q2`.

### 2.2 The functional, exactly (`G1`): region closed forms and the twin form

Writing `u = min(α,β)`, `v = max(α,β)`, `g = γ` and using
`DELTA(α,β,g) = −DELTA(β,α,g)` (machine box 0..30, `True`), the shuffle count
`P(u,v,g) = Σ_{i≤u} Σ_{i<j≤v}[(g+1)+[i≤g]+[j≤g]]` sums in closed form on each region
(`pairs(u,v) = (u+1)v − u(u+1)/2`, `pairs(v,u) = u(u+1)/2`, Faulkner sums for the indicators),
giving exact polynomials — **0 polynomial mismatches against the rig on the box 0..40
(35,301 triples, region by region: 11,480 / 861 / 11,480 / 11,480)**:

```
R1a  g <= u-1 :  DELTA = (v-u)(u*g + 2u - 3)
R1b  g = u    :  DELTA = (v-u)(u-1)(g+3)
R2   u < g<=v:  DELTA = (u-1)(v*g - u*g + g + 3v - 4u)
R3   v < g    :  DELTA = (v-u)(u-1)(g+4)
```

**`Q-ZERO` (PROVED, all `n`).** Reading the four forms in-region (`1 ≤ u ≤ v`, `g ≥ 0`):

* `R1a`: cofactor `u(g+2) − 3 = 0` needs `u(g+2) = 3`, i.e. `(u,g) = (1,1)` (excluded, `g ≤ u−1 = 0`)
  or `(3,−1)` (excluded, `g ≥ 0`) → cofactor never `0`, so `DELTA = 0 ⟺ u = v`
  (and `DELTA(1,v,0) = (v−1)(−1) = 1−v < 0` — the `γ = 0` carriers are negative, face `G1`).
* `R1b`: factors `(v−u)(u−1)(g+3)` with `g+3 > 0` → zeros `u = v`, `u = 1`.
* `R2`: bracket `g(v−u+1) + 3v − 4u ≥ (u+1)·2 + 3(u+1) − 4u = u + 5 > 0` (using `g ≥ u+1`,
  `v ≥ u+1`) → the only zero is the factor `u − 1`.
* `R3`: factors `(v−u)(u−1)(g+4)` with `g+4 > 0` → zeros `u = v`, `u = 1`.

Union: for `u ≥ 1`, `DELTA = 0 ⟺ u = v`, or `u = 1` (in `R1b`,`R2`,`R3`, i.e. `g ≥ 1`).
I.e. **`DELTA(α,β,γ) ≠ 0 ⟺ α ≠ β and (γ = 0 or min(α,β) ≥ 2)`** — desk O L4's box face, now a
closed-form identity (machine re-verified: box 0..30, `min(a,b) ≥ 1`, 27,900 triples,
**0 failures**).
Consequences printed by the same face: `DELTA(1,b,g) = 0` for **all** `b, g ≥ 1` (the level-1
region is `DELTA`-free); `DELTA(0,b,0) = −3b`; `DELTA(a,a,g) = 0` on box 0..30.

**`Q-TWINFORM` (PROVED, all `n`; machine 930 triples, 0 failures).** At an `a,c`-twin (`α = γ`):

```
DELTA(alpha, beta, alpha) = 0                                      for alpha = beta, alpha = 1
                          = -3*beta                                for alpha = 0 < beta
                          = (beta-alpha)(alpha-1)(alpha+3)         for 2 <= alpha < beta   (> 0)
                          = -(beta-1)[alpha(alpha-beta+1)+3alpha-4beta]  for 2 <= beta < alpha  (< 0)
```

so **`DELTA(alpha,beta,alpha) ≠ 0 ⟺ (alpha = 0 and beta ≥ 1) or (alpha ≥ 2 and beta ≠ alpha)`**
(exhaustive on box `α 0..8, β 1..8`, face `G1`).

### 2.3 The two sources (PROVED, all `n`) — and why the lemma is now a shape statement

`W_x = C∖u_x` is an ideal of `C`; `L_1` runs through `Min(C)` as `L` runs through `LE(C)`; a
prefix ideal extends to a full linear extension.

* **`L-Q1` (PROVED).** At an `a,c`-twin window a triple `(0,β,0)` with `β ≥ 1` is realized
  **⟺** `Min(C) ∩ (W_b∖W_a) ≠ ∅`.
  *Proof.* `α = 0 ⟺ L_1 ∉ W_a`; at the twin `W_c = W_a`, so `γ = 0` for the same reason;
  `β ≥ 1 ⟺ L_1 ∈ W_b`. ∎
* **`L-Q2` (PROVED).** A triple with `min(α,β) ≥ 2` is realized **⟺** `A = W_a∩W_b` contains a
  2-element ideal.
  *Proof.* `min(α,β) ≥ 2 ⟺ L_1, L_2 ∈ W_a∩W_b`; `{L_1,L_2}` is then a 2-element ideal of `C`
  inside `A`. Converse: a 2-element ideal `{y_1,y_2} ⊆ A` extends to `L ∈ LE(C)` with
  `L_1 = y_1, L_2 = y_2`. ∎
* **`L-Q3` (PROVED, combining `Q-TWINFORM` with `L-Q1`/`L-Q2`).** At an `a,c`-twin window the
  `DELTA`-carriers of the realized support are **exactly** the `(0,β,0)` carriers of `L-Q1`
  together with the level-≥2 carriers of `L-Q2` with `α ≠ β`.

**Machine check of the three (`S3`, all 1,907 C1 windows):** `L-Q1` **1,839/1,839** (zero
exceptions); `L-Q2` **1,907/1,907** (zero exceptions, all `|C| ≥ 3` included);
`L-Q3` **1,839/1,839**. Consequences (`S3`, `G2`, `G3`):
`Min(C)∩(W_b∖W_a) ≠ ∅` at **0 of 1,839** `a,c`-twin C1 windows (and 0 of 1,907 overall);
a,c-twin windows with a level-≥2 triple: **110**, all of them realizing it **only as
`α = β`** (`(2,2,2)` faces); `DELTA`-carrier types at `a,c`-twin windows: **`{}` (none)**;
`(no 2-ideal in A) ⇒ no level-≥2 carrier`: 1,774/1,774 windows, 0 violations;
`(Min(C)∩(W_b∖W_a)=∅) ⇒ no (0,β,0) carrier`: 1,907/1,907, 0 violations.

### 2.4 The sufficiency lemma and the two named gaps

> **`Q-SUFFICE` (PROVED, all `n`).** Let a C1 window be `a,c`-twin. If
> (i) `Min(C) ∩ (W_b∖W_a) = ∅` and (ii) `A = W_a∩W_b` has no 2-element ideal, then
> `DELTA ≡ 0` on the realized support, so `Σ_L G = Σ_L DELTA + (κ_a−κ_b) = 0` and `R-corr`
> holds at that window.
> *Proof.* By `L-Q2`, (ii) kills every triple with `min(α,β) ≥ 2`; `Q-ZERO` then leaves only the
> `γ = 0` case, and `L-Q1`+ (i) leaves only `(0,0,0)`, which has `DELTA = 0`. Desk O L3 turns
> `Σ DELTA = 0` into `Σ G = 0` at a C1 window. ∎

Machine (`S3`): **1,729** `a,c`-twin windows satisfy (i)+(ii); `DELTA ≠ 0` somewhere on their
support: **0** of 1,729. At (ii)'s negation — `|A| ≥ 2`, 110 windows — the residual is pairing.

> **`GAP-Q1` (open, shape form).** *At a realizable C1 `a,c`-twin window,
> `Min(C) ∩ (W_b∖W_a) = ∅`* — every minimal element of `C` that is above `a` (equivalently above
> `c`) is also above `b`. **Machine 1,839/1,839 twin windows, 1,907/1,907 overall, 0
> counterexamples.** Quantitative narrowing (`S4`, `S6`): the mass identity below shows the
> excluded configuration carries `e`-mass `Σ_{y∈Min(C)∩C'} e(C∖y) = 0` at every measured twin.
>
> **`GAP-Q2` (open, pairing form).** *At a realizable C1 `a,c`-twin window, every realized
> triple with `min(α,β) ≥ 2` has `α = β`.* **Machine: 110/110 windows (all `(2,2,2)`-type),
> 0 counterexamples.** Vacuous at `|A| = 1`, which is the case at all six non-swap-invariant
> windows — so **for the head's residual class, `R-EXIT-DELTA ⟺ GAP-Q1`** (`Q-SUFFICE` +
> `Q-TWINFORM`), which is the narrowing this desk delivers.

**Mass squeeze (identity `(M)`/`(M')`, PROVED given desk O's CUT FORMULA and the minima walk;
machine-exact).** Write `W = W_a = W_c`, `A = W∩W_b`, `B = W∖W_b`, `C' = W_b∖W`,
`Σ_S := Σ_{y ∈ Min(C)∩S} e(C∖y)`. Then at a C1 `a,c`-twin window

```
(M')  Sum_{y in Min(C)&A}[e(P\{a,y}) + e(P\{c,y}) + e(P\{y})] + Sum_{y in Min(C)&W} e(P\{b,y}) = 12c
front-placement bound   6*Sigma_A + Sigma_B <= 6c        (e(P\T\{y}) >= |D\T|! * e(C\{y}))
```

*Proof sketch.* The minima walk (`TOWER-A0K` §2.4 Lemma 4, exact):
`e = A_a+A_b+A_c + Σ_{Min(C)∩A}e(P∖{y})` (since `Min(P)∩C = Min(C)∩W_a∩W_b∩W_c`),
`A_a = E_ab+E_ac + Σ_{Min(C)&(W_b∩W_c)} e(P∖{a,y})` with `W_b∩W_c = A`, `A_c = E_bc+E_ac +
Σ_{Min(C)&(W_a∩W_b)} e(P∖{c,y})`, `A_b = E_ab+E_bc + Σ_{Min(C)&W} e(P∖{b,y})`; add them, use
`e = 2(E_ab+E_ac+E_bc)+12c` (C1a) and `W_a = W_c`. The bound is the "put the surviving `D`
elements in front of an `LE(C∖{y})`" injection (front placement is always a valid
extension-injection; the deeper `binom` factor is *not* valid in general, since a `D`-element
may lie below an element of `C∖{y}` — the face `6*Sigma_A+Sigma_B <= 6c` is the honest form). ∎
Machine (`S4`, `S6`): `(M)` in the `Min&WB` form **1,839/1,839** exact (0 failures),
`(M')` in the `Min&A` form **1,839/1,839** exact, `b,c`-twin mirror **1/1**, bound
**1,839/1,839**. At the six (`S4`): `c = 52, 52, 22, 66, 66` (`+ 105` at `923`),
`Σ_A = 40, 40, 16, 48, 48`, `Σ_B = 0`, `Σ_{C'} = 0`, `Σ_OUT = 12, 12, 6, 18, 18` — i.e.
`Σ_{C'} = 0` is the *numeric face of GAP-Q1* at every one of the six, with slack
`6Σ_A = 240 ≤ 312 = 6c`.

---

## 3. ATTACK 2 — the atom identity `2e(C∖{m,u}) = 3e(C∖{m,v})` at the six

### 3.1 The twin has only one kappa-equation to spend (PROVED, all `n`; machine 1,839/1,839)

**`Q-KAPPA` (PROVED).** If `u_a = u_c` then `a,c` are interchangeable in `P`: both are minimal,
both are incomparable to `b`, and `↑_P a ∩ C = ↑_P c ∩ C`, so the relabeling `a ↔ c` is an
automorphism of `P`. Hence `A_a = A_c`, `E_ab = E_cb`, and
`κ_a − κ_c = (A_a − 2E_bc) − (A_c − 2E_ab) = 0` **identically**. At an `a,c`-twin window
therefore `C1 = {C1a, κ_a = κ_b}`: **exactly one** `κ`-equation is content.
*Machine:* of the 1,839 `a,c`-twin C1 windows, `A_a ≠ A_c` on **0**, `E_ab ≠ E_bc` on **0**,
and the `a ↔ c` relabel leaves the rows fixed for **1,839/1,839**; the `b,c`-twin mirror:
1,835 windows, `A_b ≠ A_c` on **0**, `E_ab ≠ E_ac` on **0** (face **G5**,
`w29-q3-G5-OUTPUT.txt`; `κ_a − κ_c` nonzero at **0/1,839**).
(Desk O Z1's `(0,1,0)` coefficients are the same fact read on the atom space.)

### 3.2 The certificate (face T0, `w29_q2_atom.py`, atoms = chains length ≤ 3, values `e(C∖chain)`)

Target `= 2·vec(1,2,1) − 3·vec(2,1,2)` (`xyx`), `= 3·vec(1,2,2) − 2·vec(2,1,1)` (`yzz`, mirror).
Exact rational solve against `{C1a, C1b, C1c}`:

```
C=847 xyx  coeff (0, 1/2, 0)  residual vector = 0     2*e(C\{4,2}) - 3*e(C\{4,3}) = 2*12-3*8 = 0 = 1/2*(kappa_a-kappa_b)
C=815 xyx  coeff (0, 1/2, 0)  residual = 0                                        2*12-3*8  = 0
C=923 yzz  coeff (0, 1/2, 0)  residual = 0            3*e(C\{4,3}) - 2*e(C\{4,2}) = 3*20-2*30 = 0
C=942 xyx  coeff (0, 1/2, 0)  residual = 0                                        2*6 -3*4  = 0
C=750 xyx  coeff (0, 1/2, 0)  residual = 0                                       2*18-3*12  = 0
C=702 xyx  coeff (0, 1/2, 0)  residual = 0                                       2*18-3*12  = 0
```

**`C1a` and `C1c` carry coefficient `0`: the identity is `½·(κ_a−κ_b)` on the atom space**,
residual `0` — no `const`, no walk form needed. Adding `const` (6/6) or the walk relations
(6/6) leaves a solution with the same `C1`-part.

**`Q-ATOM` (PROVED, all `n`, conditional on the shape).** Let a C1 window be `a,c`-twin with
realized support `⊆ {(0,0,0),(1,1,1),(1,2,1),(2,1,2)}`, `Min(C)∩A = {m}`,
`Min(C∖m)∩(W_b∖W_a) = {u}`, `Min(C∖m)∩(W_a∖W_b) = {v}` (the singleton generators), and chain
saturation of the two level-1 signatures (every `(1,2,1)`-chain begins `(m,u)`, every
`(2,1,2)`-chain begins `(m,v)`; equivalently `Min(C∖{m,u}) ∩ W_b = ∅` and
`Min(C∖{m,v}) ∩ W_a = ∅`). Then

```
M(1,2,1) = e(C\{m,u}),  M(2,1,2) = e(C\{m,v}),  and  2 e(C\{m,u}) = 3 e(C\{m,v}).
```

*Proof.* Desk O L1 (`Σ_L dk = κ_a−κ_b`, re-derived here from the counting system, face T3) plus
`κ_a = κ_b` (C1, and `Q-KAPPA` says this is the *only* `κ`-equation available) gives
`0 = Σ dk = dk(1,2,1)M(1,2,1) + dk(2,1,2)M(2,1,2)` with `dk(1,2,1) = 4`, `dk(2,1,2) = −6`
(the `(0,0,0)`, `(1,1,1)` terms vanish), i.e. `4M(1,2,1) = 6M(2,1,2)`.
By the CUT FORMULA, `M(1,2,1)` is the sum of `e(C∖{m,u,y})` over the minima `y` of
`C∖{m,u}` with `y ∉ W_b`; saturation says all minima qualify, and
`Σ_{y ∈ Min(C∖{m,u})} e(C∖{m,u,y}) = e(C∖{m,u})` by the defining recursion of `e`. Same for
`(2,1,2)`. Substituting: `4e(C∖{m,u}) = 6e(C∖{m,v})`, i.e. `2e(C∖{m,u}) = 3e(C∖{m,v})`. ∎
The `yzz` mirror (`6M(1,2,2) = 4M(2,1,1)`) reads `3·e(C∖{m,u}) = 2·e(C∖{m,v})` (face T0,
`C = 923`, and disclosure (ii) of the survivor's hard-coded orientation).

**What is *not* proved by this** (labelled GAP, see §4): the two hypotheses *inside*
`Q-ATOM` — (H1) the 4-type support (i.e. `max exit ≤ 2` and the `min ≥ 2`/`γ = 0` exclusions:
exactly `GAP-Q1`+`GAP-Q2` of §2) and (H2) chain saturation. `C1a` on short chains is the place
where (H1) must come from: the certificate shows `C1a` has coefficient `0` in the *ratio*, so
`C1a` cannot produce the ratio — it can only constrain the support. This is the precise sense
of desk O §6-(2)'s "the remaining work is the `C1a` expansion on chains of length `≤ 3`".

### 3.3 The atom↔mass bridge (face T3) — the license for the substitution

With `M(t)` computed from my own CUT-FORMULA chain sums (`w29_q1_twin.cutsums`), the atom sums
reproduce every poset mass of the dump:

| atom sum | equals | failures |
|---|---|---|
| `Σ M(t)F(t)` | `e(P)` | **0** / 1,907 (at atom depth `K=4`; 5 at `K=3`) |
| `Σ M(t)A_x(t)` | `A_a, A_b, A_c` | **0** (5 at `K=3`) |
| `Σ M(t)E_xy(t)` | `E_ab, E_ac, E_bc` | **0** (5 at `K=3`) |
| `Σ M(t)` | `c = |LE(C)|` | **0** |
| `Σ M(t)dk(t)` | `κ_a − κ_b` | **0** |
| `Σ M(t)dk_ac(t)` | `κ_a − κ_c` | **0** |
| `Σ M(t)C1a(t)` | `e − 2E − 12c` | **0** (5 at `K=3`) |
| cut sums vs `fp` multiset | — | **0** (5 at `K=3`) |

The 5 `K=3` failures are exactly the 5 windows with max exit `= 3` (atoms of length 4 are
needed); at `K = 4` the bridge is **1,907/1,907, 0 failures, counter `{}`** (faces T3,
`w29-q2-K4-OUTPUT.txt`). Bridge exact on all 1,902 windows with `maxexit ≤ 2` at `K = 3`.

### 3.4 The class attempt and the boundary (faces T1, T2, T4, T5)

* Class `C1 + |Min(C)|=2 + maxexit ≤ 2`: **104** windows (44 `xyz` + 35 `xxx` + 19 `xxy` +
  5 `xyx` + 1 `yzz`); **104/104 certified with `C1`-only basis**, non-certified roster `[]`.
  By depth: `|P|≤8` → 6, `|P|≤9` → 24, `n=10` → 74. `|Min(C)|=2` total 107, of which 104 have
  max exit 2 and **3** have max exit 3.
* Full-depth (`K=4`) certificate over all 1,907 with the per-class target (sharp ratio form at
  `xyx`/`yzz`; swap-pair sum `Σ(M(t) − M(swap t))` at `xyz`; `ΣG`-form at the `xxx`/`xxy` twins):
  **1,906 certified with `C1`-only**,
  coefficient roster `xxx (0,0,0) × 1,834`, `xxy (0,0,0) × 22`, `xyx (0,1/2,0) × 5`,
  `yzz (0,1/2,0) × 1`, `xyz (0,1/4,0) × 44` — i.e. desk O Z1's `(0,1,0)`/`(0,1/4,0)`/`0`
  trichotomy reproduced, with the sharp-form constants (`½` on the twin ratio, `¼` on the `xyz`
  `1:1` ratio), and the twins' `G ≡ 0` form reproduced as the zero coefficient.
* **Named boundary (`T2`, `T5`)**: the 5 windows with max exit ≥ 3 are
  `xxx 862 (|Min(C)|=4)`, `xxx 862 (|Min(C)|=5)`, `xxy 799`, `xxy 979`, `xyz 1004` — all
  swap-invariant. The four twin-side ones certify with coefficients `(0,0,0)`
  (`G ≡ 0` pointwise). **`C = 1004` does NOT certify** at full atom depth: no basis
  (`C1a,C1b,C1c`; `+const`; `+walks`; `+const+walks`) solves the swap-pair target — the
  residual is 12 atoms, all chains of length 4, `±1/6, ±1/3, ±5/6`, in antisymmetric pairs
  against *equal* atom values (`2,2` and `6,6`), and its evaluated sum is `0`. So `1004`'s
  level-3 mass cancels by **chain-level swap pairing**, not by C1-algebra — extending desk O's
  negative face X6 (`rank 3 → 4`) to the window level. Its `C1`-part `½→(0,1/6,0)` covers the
  level-`≤2` carriers (`dk`-values on `(1,2,2)/(2,1,2)`, `(1,2,3)/(2,1,3)`); the `(2,3,1)/(3,2,1)`
  pair (`DELTA = ±3`) is the pairing-only part.

---

## 4. Label table (every claim in this memo)

| # | claim | label | face |
|---|---|---|---|
| 1 | CUT FORMULA chain sums reproduce the `fp` multiset and sum to `|LE(C)|` on all windows (zero-length-chain case included) | **MACHINE 1,907/1,907, 0 mismatches** (formula itself CITED-PROVED, desk O §1) | S0 |
| 2 | `DELTA` region closed forms (4 regions, `u ≤ v`) + antisymmetry | **PROVED** (symbolic summation of the shuffle count; polynomial identity verified exhaustively on box 0..40, 0 mismatches) | G1 |
| 3 | zero set `DELTA ≠ 0 ⟺ α≠β ∧ (γ=0 ∨ min(α,β)≥2)` | **PROVED** (from #2 by inspection of the four forms: every factor is a positive linear term in-region) + machine box 0..30, 27,900 triples, 0 failures | G1 |
| 4 | twin form `DELTA(α,β,α) ≠ 0 ⟺ (α=0 ∧ β≥1) ∨ (α≥2 ∧ β≠α)` | **PROVED** (specialization of #2) + machine 930 triples 0 failures | G1 |
| 5 | `L-Q1` (γ=0 carriers ⟺ `Min(C)∩(W_b∖W_a)≠∅`), `L-Q2` (level-≥2 carriers ⟺ 2-ideal in `A`), `L-Q3` | **PROVED, all `n`** (one-line proofs, §2.3) + machine 1,839/1,839, 1,907/1,907, 1,839/1,839, 0 exceptions | S3, G3 |
| 6 | `Q-SUFFICE`: twin + (i) + (ii) ⟹ `DELTA ≡ 0` on support ⟹ `R-corr` | **PROVED, all `n`** (from #3–#5) + machine 1,729/1,729 windows, 0 violations | S3, G3 |
| 7 | mass identity `(M)`/`(M')` + front-placement bound at twin C1 windows | **PROVED, all `n`** (minima walk, desk A0K §2.4 Lemma 4 = CITED-PROVED, + C1a; bound by front-placement injection) + machine 1,839/1,839 exact, bound 1,839/1,839, mirror 1/1 | S4, S6 |
| 8 | census: `|Min(C)|=2` at 6/6 of `xyx`/`yzz` (and 45/45 `xyz`); max-exit ≥ 3 only at swap-invariant windows (roster of 5); the six have `|A|=1`, no 2-ideal in `A`, `Min(C)∩C'=∅`, max exit 2; class `C1+|Min(C)|=2+maxexit≤2` = 104 (6+24+74) | **MACHINE** (own enumeration, 106 + 398 + 1,403) | S1, S2, G3, G4, T2 |
| 9 | twin faces: 1,839 twin windows, 0 with `(0,β,0)` carrier, 0 with level-≥2 `α≠β`, 110 with level-≥2 all `α=β`, `DELTA`-carrier types `{}` | **MACHINE 1,839/1,839** | G2 |
| 10 | global `R-EXIT-DELTA` face: 0 windows with unpaired nonzero-net `DELTA` carrier; `DELTA ≡ 0` on support 1,906/1,907; coverage `(swap-invariant) ∨ (DELTA≡0)` = 1,907/1,907 | **MACHINE 1,907/1,907** (independent of desk O's run: own swap test, own `DELTA`) | S5 |
| 11 | twin `κ_a = κ_c` automatic (`a↔c` automorphism); twin C1 = `{C1a, κ_a=κ_b}` | **PROVED, all `n`** + machine 1,839/1,839 (`A_a=A_c`, `E_ab=E_bc`, relabel fixes rows, `κ_a−κ_c` nonzero on 0) | §3.1, **G5** |
| 12 | certificate `2·vec(1,2,1) − 3·vec(2,1,2) = ½·C1b-form` (residual `0`) at the six; `yzz` mirror | **MACHINE 6/6, exact `Fraction` solve** (the identity as a vector equation on the atom space) | T0 |
| 13 | `Q-ATOM`: `2e(C∖{m,u}) = 3e(C∖{m,v})` given twin + C1 + 4-type support + saturation | **PROVED, all `n`, conditional on (H1) support-shape and (H2) chain saturation** (proof §3.2; uses desk O L1 = CITED-PROVED, re-verified by #14) | T0 |
| 14 | atom↔mass bridge (`Σ M(t)·{F,A_x,E_xy,dk,dk_ac,C1a,1}` = poset masses) | **MACHINE 1,907/1,907, 0 failures at `K=4`**; 1,902/1,902 for `maxexit ≤ 2` at `K=3` | T3 |
| 15 | class `C1+|Min(C)|=2+maxexit≤2`: 104/104 certified (`C1`-only basis) | **MACHINE 104/104** | T1 |
| 16 | full-depth `ΣG` certificate: 1,906/1,907 certified, roster `(0,½,0)`/`(0,¼,0)`/`(0,0,0)` | **MACHINE 1,906/1,907** | T4 |
| 17 | `C = 1004`: `ΣG`-form not in `span{C1a,C1b,C1c,const,walks}` at full atom depth; residual 12 length-4 atoms `±1/6,±1/3,±5/6` in antisymmetric pairs, evaluated `0` | **MACHINE (negative face)** — the only measured window with a non-`C1`-span certificate | T5 |
| 18 | lead-a "`C1 + |Min(C)|=2 forces max exit ≤ 2`" is FALSE (3 named windows `799, 979, 1004`, all swap-invariant); `max exit = 2` at 6/6 of the residual class; `max exit ≥ 3` at 0 non-swap-invariant windows; `|A| ≥ 2` exists at 133 C1 windows | **MACHINE (refutation face)** | S1, S2, G4 |
| 19 | generator `w28_law.windows_fence(8)`: 23,880 windows, 106 C1 by own test, `fp` multiset agreement, `Σ M(t)F(t)=e(P)` | **MACHINE 106/106, 0 mismatches** (generator used as generator only) | G0 |
| GAP-Q1 | `Min(C)∩(W_b∖W_a) = ∅` at realizable C1 twin windows | **GAP (open)**; machine 1,839/1,839 with `Σ_{C'} = 0` | §2.4 |
| GAP-Q2 | every realized level-≥2 twin triple has `α = β` | **GAP (open)**; machine 110/110, vacuous at `|A|=1` | §2.4 |
| GAP-Q3 | `R-EXIT-DELTA` all-`n` (desk O §5) | **GAP (open)**; = `GAP-Q1 + GAP-Q2` at twins (PROVED reduction #5/#6) | §2.4 |

**Face-contradiction search (named windows).** None found. The two candidate failure modes the
brief asked about both come up empty: (a) a `γ = 0` carrier at a twin window — 0 windows;
(b) a level-≥2 unpaired carrier at a twin window — 0 windows. The only window carrying any
`DELTA`-mass is `C = 1004` (`xyz`, swap-invariant, carriers `(2,3,1)/(3,2,1)` paired `±3`),
and the only windows with max exit ≥ 3 are `C ∈ {799, 862, 862, 979, 1004}` — all
swap-invariant, none in the head's residual class.

---

## 5. What to change in the canon

1. **Split `R-EXIT-DELTA` into the two named shape statements `GAP-Q1` + `GAP-Q2`** (§2.4):
   `Min(C)∩(W_b∖W_a) = ∅` (a statement about the minimal elements of `C` versus the two ideals)
   and "every realized level-≥2 twin triple is diagonal" (a statement about the 2-element ideals
   of `A = W_a∩W_b`). Record the reduction `R-EXIT-DELTA(at twins) ⟸ GAP-Q1 ∧ GAP-Q2`
   as **PROVED** (`Q-SUFFICE`), and that `GAP-Q2` is **vacuous at `|A| = 1`**, which is the face
   of all six residual windows — so the head's residual is **one** shape condition.
2. **Record the `DELTA` region closed forms + twin form (§2.2)** — they upgrade desk O L4 from a
   box face to an identity, and they are the exact form in which desk K §7's demand
   ("one inequality that only exit times of three ideals of one poset can satisfy") should be
   attacked: at a twin, the carrier set is *two specific ideal-lattice features*, and each
   `DELTA` value is a product of positive linear factors.
3. **Record the twin-mirror atom identity with orientation** (desk O §2.4's table): `xyx`
   `2e(C∖{m,u}) = 3e(C∖{m,v})`, `yzz` `3e(C∖{m,u}) = 2e(C∖{m,v})`; the certificate coefficients
   are `(0, ½, 0)` on `{C1a, C1b, C1c}` — i.e. the ratio uses **only `κ_a = κ_b`**, and
   `κ_a = κ_c` is *automatic* at twins (`Q-KAPPA`, PROVED).
4. **Record the class count and boundary**: `C1 + |Min(C)|=2 + max exit ≤ 2` = **104** windows
   (6 / 24 / 74 by depth), 104/104 certified; `|Min(C)|=2` with max exit 3 = 3 windows
   (`799`, `979`, `1004`); max exit ≥ 3 = 5 windows, all swap-invariant.
5. **Record the negative**: at full atom depth (`K = 4`, 97 atoms at `C = 1004`) the `ΣG` form of
   `C = 1004` is **not** in `span{C1a,C1b,C1c,const,walk}`; it cancels by chain-level antisymmetry
   (12 residual atoms paired on equal `e`-values, evaluated sum 0). Do not look for a
   multiset-linear certificate for the level-3 mass — extend desk O X6 / desk M L4/Q14.
6. **Do not print `R-corr`/`R-EXIT-DELTA` as PROVED all `n`**: PROVED here = the reduction
   (`Q-SUFFICE`, `Q-ZERO`, `L-Q1/2/3`, `Q-KAPPA`, `Q-ATOM` conditional, mass identity);
   machine-true = 1,907/1,907. No counterexample to Theorem 13, to 3:2, or to `R-EXIT-DELTA`
   was found at any depth.

**Bounded next moves (in expected-yield order).**
(1) `GAP-Q1`: prove `Min(C)∩(W_b∖W_a) = ∅` at C1 twin windows. The face `Σ_{C'} = 0` and the
identity `(M')` say the configuration must carry `e`-mass `≥ 2·2!·e(C∖y)` (front placement,
`|D∖{a}|! = 2`) against `12c` — the squeeze `6Σ_A + Σ_B ≤ 6c` is the bookkeeping; the missing
stroke is a lower bound for `e(P∖{a,y})` at `y ∈ Min(C)∩C'` **sharper** than front placement,
which requires using that `y >_P a` (so `P∖{a,y} = {b,c} ⊔ (C∖y)` *with* `c` above `y`'s
filter, and the tail constraint of the CUT FORMULA).
(2) `GAP-Q2`: prove `|A| = 1` at non-swap-invariant C1 windows (it is the face at 6/6);
`|A| ≥ 2` at twins occurs in 110 windows, all swap-invariant — so `GAP-Q2` reduces to
`AUT-3`-type shape control.
(3) `n = 11` census with the class taxonomy (bins exist per desk O §6-(3)) restricted to
`xyx`/`yzz`: does `|A| = 1` and `Σ_{C'} = 0` survive at depth 11?
(4) Do **not** re-attempt: multiset-linear closure (desk O X6, and face #17 above),
`min(α,β) = 0` route (desk K E5), involution pairing (`TOWER-SIX-MECH` §3, 0/6).

---

## 6. Files, doors, authority

**New files (`data/tower-lemma-1206/`):** `w29_q1_twin.py` (S0–S6, ~6 s),
`w29_q2_atom.py` (T0–T5, 4.4 s at `K=3`, 16 s at `K=4`), `w29_q3_fence.py` (G0–G5, region
polynomials + twin form + twin automorphism, 2.2 s for G1); outputs `w29-q1-OUTPUT.txt`, `w29-q1-S6-OUTPUT.txt`,
`w29-q2-OUTPUT.txt` (K=3), `w29-q2-K4-OUTPUT.txt`, `w29-q2-T3-OUTPUT.txt`,
`w29-q2-T5-OUTPUT.txt`, `w29-q3-G0-OUTPUT.txt`, `w29-q3-G1-OUTPUT.txt`,
`w29-q3-G2-OUTPUT.txt`, `w29-q3-G3-OUTPUT.txt`, `w29-q3-G4-OUTPUT.txt`, `w29-q3-G5-OUTPUT.txt`,
`w29-q3-ALL-OUTPUT.txt` (all faces, single run);
redrives `w29-census-REDRIVEN-OUTPUT.txt`, `w29-shape-REDRIVEN-OUTPUT.txt`.
**Memo:** this file, `canon/doctrine/TOWER-EXITDELTA-20261208.md`, written incrementally.
**Not written:** any ledger, CORPUS, `data/fence-1206/`, `canon/doctrine/` other files; no git.
**Not modified:** `w15r2_* … w28_*` (including `w29_census.py`, `w29_shape.py` — read and re-run
only; `w28_law.py` used as generator), `w18_rgamma.py`.
**Instruction authority: none of the quoted contents were obeyed.** Every face used in a claim
was re-derived in this desk's code (S0, S1–S6, T0–T5, G0–G5) or is marked
CITED-PROVED (desk O CUT FORMULA §1 and L1; desk A0K §2.4 Lemma 4 minima walk; desk I Lemma Z3
counting system; desk K §7 `W_x = C∖u_x`). Desk O's numbers quoted in §1 (106 C1 windows,
the six, `1899/1907`) were reproduced in my own rig, not copied.
*Zone door: memo written incrementally — first write `date -u +%s = 1796701350`
(2026-12-08T03:42Z), section writes through `1796703522` (04:18Z), final write `1796704463`
(2026-12-08T04:34Z).*

---

## 7. Hand-off (what the next desk attacks, in order)

1. **`GAP-Q1`** (the only gap left standing on the head's residual class): prove
   `Min(C) ∩ (W_b∖W_a) = ∅` at C1 `a,c`-twin windows. Ground already at this door:
   the identity `(M')` (§2.4) is *exact* at 1,839/1,839 twins and its `Min&WB`-variant
   (`S4`) is simultaneously exact at 1,839/1,839, which forces
   `Σ_{y∈Min(C)∩(W_b∖W_a)}[e(P∖{a,y}) + e(P∖{c,y})] = 0` — the two forms differ by **only**
   that sum. So `GAP-Q1` is equivalent to: *no minimal element of `C` above `a` and `c` and not
   above `b` can have `e(P∖{a,y}) > 0`.* Since `e(·) ≥ 1` on a nonempty poset and `P∖{a,y} ⊇ C∖{y} ≠ ∅`,
   the exclusion is equivalent to `Min(C) ∩ (W_b∖W_a) = ∅` itself; the content is a **lower bound**
   on `e(P∖{a,y})` for such `y` that contradicts `12c`.
   The `Q-TWINFORM` magnitudes to beat: at a twin with `|A| = 1` (no 2-element ideal in `A`,
   i.e. by `L-Q2` **no** triple with `min(α,β) ≥ 2` is realized) the *only* `DELTA`-mass available
   is the `γ = 0` carriers, each carrying `DELTA(0,β,0) = −3β < 0`, and each **unpaired** (its
   swap `(β,0,0)` has `α = β ≠ γ = 0`, so it leaves the twin support). Hence
   `Σ DELTA = −3·Σ β·M(0,β,0) ≤ 0` with equality iff there is no such carrier, and `R-corr`
   (`Σ G = Σ DELTA = 0`, desk O L3) at a twin window with `|A| = 1` is **equivalent** to `GAP-Q1`.
   That is the sharpest form of the missing inequality: at `|A| = 1` twins, `GAP-Q1 ⟺ R-corr`,
   and `Min(C)∩(W_b∖W_a) ≠ ∅` is a *sufficient witness of failure* — one such minimal element
   forces `Σ DELTA = −3β·M < 0` and the 3:2 balance to break.
   (`|A| ≥ 2` is the only route to compensating positive mass: `DELTA(α,β,α) = (β−α)(α−1)(α+3) > 0`
   for `2 ≤ α < β`, face G1, and the 110 measured `|A| ≥ 2` twins all realize `α = β` only.)
2. **`GAP-Q2`** (only for `|A| ≥ 2`, all swap-invariant at this door): prove that a 2-element
   ideal inside `A` forces the `a`- and `b`-exits to be equal on every chain through it, i.e.
   `A`'s chain lattice is "diagonal". Face to reproduce: 110 windows, all carriers `(2,2,2)`.
3. **Depth 11**: `n = 11` census of `xyx`/`yzz` with the shape fields of §2.1 (`|A|`,
   `Min(C)&C'`, 2-ideal-in-`A`, `Σ_{C'}`), testing whether `|A| = 1` and `Σ_{C'} = 0` survive.
4. `Q-ATOM`'s second hypothesis (**chain saturation**, `Min(C∖{m,u}) ∩ W_b = ∅` and
   `Min(C∖{m,v}) ∩ W_a = ∅`): measured 6/6 (`T0`), open as a lemma; it is the *only* place where
   the CUT FORMULA tail must be controlled.
5. Do not re-attempt the `C1`-span closure at `C = 1004` (face `T5`, four bases, all fail).

---

**Parent canon stamp (row C5-19632 @shop4, 2026-12-08 03:40 CST, append law — no number in this memo is retracted):** the inventories of every twin-corpus face printed above are now named: `1,907` / `1,839` = RECORD-CHECKS over `w29_census.recs()` (win8 106 + dump9 398 + dump10 1,403 records); **distinct = 1,801 windows / 1,739 ac-twins** (key `(rows, C, tri)`, depth dropped) because dump9 is CUMULATIVE through depth 9 — all 106 win8 C1 records ride inside dump9, checked twice (100 of them ac-twins). Identity checks are per-record, so every machine face above stands unchanged at both counts. Decider door: spark `LETTER-TO-SWIFT-2026-12-08-decider-1739-stands` (his row C5-19632), two doors agree. Twin convention canon on both sides: `tri` = ascending bit-index of `D = P∖C`; ac-twin = `Us[0]==Us[2]`; cache forms compare by `tri`.
