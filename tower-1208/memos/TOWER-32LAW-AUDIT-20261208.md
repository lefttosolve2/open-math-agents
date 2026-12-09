# TOWER-32LAW-AUDIT — adversarial audit of desk N's 32-LAW chain (L1–L9)

**Subject:** `canon/doctrine/TOWER-32LAW-20261207.md` (desk N, 350 lines; seat: 1.5B local).
**Auditor:** fresh eyes, no prior part in the 32LAW desk, no access to its rig.
**Date:** 2026-12-08 (memo write `date -u +%s = 1796697330`; host clock Mon 2026-12-07 20:35 CST).
**Read for context only:** `TOWER-RGAMMA-20261207` (§0.1 lines 30–38, §1 lines 104–117, §2 lines
126–142 incl. 132–134, §3 line 161), `TOWER-EXCHANGE-20261207`, `TOWER-SIX-MECH-20261207`.

**Independence.** Every number in this memo is printed by code written for this audit:
`data/tower-lemma-1206/w28_law.py` (Q1–Q6, fence sweep, dump rebuild) and
`w28_faces.py` (printed-face audit), outputs `w28-AUDIT-OUTPUT.txt`, `w28-faces-OUTPUT.txt`.
No `w25_*` script was read, imported or executed. From `w18_rgamma.py` I imported **only**
`read_bin` (bin file format), `pair_counts` (subset-DP pair counter, used as a *second engine*
against my own pair DP) and `insert_below` (constructing `Q = P + z`). `d3`, `F`, `T`, `dk`, `G`,
the Z3 sums, the first-position enumerator, the subset DP, the ideal enumeration and the
Gaussian elimination are all mine. `Fraction` throughout; no floats in any claim (the one float
temptation — an orthonormal basis — was replaced by an exact normal-equation solve).

**Why `d3` is re-derived, not quoted.** Desk I's compact form is `d3 = P(α,β,γ) − P(β,α,γ)` with
`P(u,v,g) = Σ_{0≤i<j, i≤u, j≤v}[(g+1)+[i≤g]+[j≤g]]` (RGAMMA lines 37–38, proof at 132–134).
Taking that formula on trust would audit nothing. I derived `d3` from the gap model directly:
enumerate the placement `(i,j,k)` of `(a,b,c)` into the gaps of one extension `L` with
`i ≤ α, j ≤ β, k ≤ γ`, weight it by the within-gap orderings `∏ n_g!`, and cancel the same-gap
placements (at `i = j` the two orders of `a,b` inside one gap occur equally often). That is
`Σ_{i<j} ∏n_g! − Σ_{i>j} ∏n_g!` over the box. It agrees with the memo's `P`-difference on
**all 2,197 triples of box 0..12, 0 mismatches** — so the formula is right *and* independently
reached, not merely copied.

---

## 0. Verdict

> **DEFECT FOUND — one, scoped, non-load-bearing. All nine numbered links reproduce.**
>
> The chain L1–L9 stands as machine-labelled: every count in the memo that I could recompute
> came out with the same numerator and the same zero. The defect is a **printed closed form**,
> `§3 L5` line 222: *"Values: `G(1,2,γ) = 2(γ+1)`"* — **false for every `γ ≥ 3`** (true value
> `G(1,2,3) = 7`, printed form says 8; in general `G(1,2,γ) = γ+4` for `γ ≥ 3`). The same memo's
> own carrier roster lists `(1,2,3) → G = +7` twice (`§1` line 121, `§5` Q13 line 294), so the
> sentence contradicts its own desk. Detail and fix in `§7` below.

| link | claim | my face | status |
|---|---|---|---|
| L1 | R1 identity re-verified | **23,880/23,880** (all windows, both sides `Fraction`) + **1,403/1,403** + 398/398 rebuilt from `rows`/`C` | holds |
| L2 | `p = ½+Δ3/2e`, `q = ½+Δ2/2A_c`, masses `u_<`, `v_<` | 0 mismatches on 1,403 + 398 + 23,880; `u_<`,`v_<` integral and summing to the DP pair counts | holds |
| L3 | C1 span rank 3, box-stable | rank **3** on boxes 0..8, 0..10, 0..12, 0..14 | holds |
| L4 | `rank{C1,T} = 4` ⇒ no algebraic identity | rank **4** on all four boxes; `T ∉ span`; `ΣT=0` not forced | holds |
| L5 | `T = dk + G`, `Σdk = κ_a−κ_b` | 0 failures on 2,197 triples (but see `§8.1`: this one is a tautology); `Σdk = κ_a−κ_b` **0/1,403, 0/398, 0/23,880** | holds |
| L6 | R-corr ⇔ `ΣG = 0` | `ΣG = 0` on **1,403/1,403**, **398/398**, **106/106**; `2·LHS = ΣT` 0 mismatches, two engines | holds |
| L7 | C1-true witnesses with `ΣG = ∓6, +6, +12`, 0 realizations | all four recomputed exactly (incl. `e=50, A=(12,14,12), E=(4,5,4), κ=(4,4,4), μ=126`); 0 realizations at 3 depths, both match types | holds |
| L8 | named gap, 3:2 exchange in `G`-units | six-carrier roster reproduced (C = 847, 815, 942, 750, 702, 923; k = 4,4,2,6,6,10); no C1 counterexample at any depth | holds |
| L9 | antisymmetry disposes 1,397/1,403 | 1,397 swap-invariant multisets + 6 non-swap, cross-tab exact | holds |
| — | `G(1,2,γ) = 2(γ+1)` (L5, line 222) | **false for γ ≥ 3** | **DEFECT** |

---

## 1. `d3`, `T`, `dk`, `G` and the `Σdk` identity (task 1)

**Definitional source, cited.** RGAMMA line 34 (`c`, the three `E`-sums), line 35 (`A_a` and the
cyclic family), line 36 (`e = ΣF`, `F` = gap-shuffle count), line 37 (`N_P(a<b) − N_P(b<a) = Σd3`,
`d3 = P(α,β,γ) − P(β,α,γ)`), line 38 (`P`). Proof of the firstpos normal form: RGAMMA §2,
lines 126–142 (the `d3` argument is the paragraph at 132–134). Desk N restates the same three
objects in its `§2` (lines 145–148) and in `§3 L5` (lines 215–218).

**Own derivation** (`w28_law.d3_direct`): for one extension `L` with first positions
`(α,β,γ) = (first gap-index of a, of b, of c)`,

```
d3(α,β,γ) = Σ_{0≤i≤α, 0≤j≤β, i≠j, 0≤k≤γ} sign(j−i) · ∏_g n_g!
```

(`n_g` = multiplicity of gap `g` in `{i,j,k}`). Same-gap placements drop out because inside one
gap `a` and `b` are ordered uniformly. Checked against the memo's `P`-difference on the whole
box 0..12: **2,197 triples, 0 mismatches** (so both derivations agree; neither was trusted).

From it: `T = d3 + (min(α,β)+1)(β−α)`, `dk = (γ+3)(β−α) + min(β,γ) − min(α,γ)`,
`G = d3 + (min(α,β)−γ−2)(β−α) + min(α,γ) − min(β,γ)`.

| face | box 0..12 (2,197 triples) |
|---|---|
| `T = dk + G` | 0 failures |
| `G` antisymmetric in `(α,β)` | 0 failures |
| `G = 0` at `min(α,β) = 0` | 0 failures |
| `G(1,2,1), G(2,1,2), G(1,2,2), G(2,1,1)` | `+4, −6, +6, −4` (memo `§0.4`, `§3 L5`) |
| `G(1,3,1), G(2,3,2)` | `+8, +10` (memo `§3 L5`) |

**The load-bearing half of L5 is not the split, it is the sum.** `Σ_L dk = κ_a − κ_b` was checked
against `κ` from the DP on `P` — **0 mismatches on 1,403 (n=10) + 398 (|P| ≤ 9) + 23,880
(|P| ≤ 8)**, with `A, E` taken from the subset DP (not from the dump fields) and again with the
dump's own `A, E`. I also rebuilt every dump record from `rows` and `C` alone — my own
`LE(C)` enumeration regenerated the `fp` field **exactly (0/1,403 and 0/398 mismatches)** — so
nothing here rides on trusting the dump's triples.

---

## 2. L6: `ΣG = 0`, and the two engines for `ΣT = 0` (task 2)

Two independent routes, per window:

* **fp route** — `Σ_L G(fp(L))` from the multiset of triples only;
* **pair-count route** — `e(p−½) + A_c(q−½) = (N_P(a<b) − e/2) + (N_{P∖c}(a<b) − A_c/2)`, with
  `N_P` from *my* ideal-sum DP and, separately, from `w18.pair_counts` (engine B).

| depth | windows | `ΣG = 0` | `2·LHS = ΣT` | my DP vs engine B | R1 `N_Q(a<b) − μ/2 = LHS + (κ_a−κ_b)/2` |
|---|---|---|---|---|---|
| `\|P\| ≤ 8` (bins lvl1..8) | 23,880 | C1: **106/106** | 0 mismatches | 0 disagreements | **0 failures on all 23,880** |
| `\|P\| ≤ 9` (dump-9) | 398 | **398/398** | 0 | 0 | 0 |
| `n = 10` (dump-10) | 1,403 | **1,403/1,403** | 0 | 0 | 0 |

`μ = e(Q)` matched the Z3 `μ`-sum on all 1,403 + 398 + 23,880 (`Q = P+z` built with
`insert_below`, `e(Q)` from my DP). `λ_Q(a,b) = ½` on **1,403/1,403** (`2·N_Q(a<b) = μ`), the
memo's Q17 face.

Context for L9's framing: `ΣT = 0` on 6,043 of 23,880 windows overall (memo Q4 face reproduced),
and **10,233 non-C1 windows also have `ΣG = 0`** — the functional's vanishing is generic; what C1
does is make it *required*. That is exactly the memo's point, and the number is worth recording so
nobody later reads "ΣG = 0" as a C1 fingerprint.
[INVENTORY NAMED 12-08, row C5-19617, per spark letter 585cb03a: these two counts are faces of the
LABELED fence inventory — posets from `fence-1206/lvl1..8.bin` in their stored labeling, all upsets
`C` with `|D|=3` antichain complement, `C=∅` excluded: 23,880 labeled windows = 23,880 distinct
(n,rows,C) keys over 9,194 isomorphism classes. The counts are labeling-dependent (relabeled
isomorphic windows flip ΣG 0 → ±888); per-isomorphism-class counting is a DIFFERENT, unclaimed face.
No number in this memo changes.]

---

## 3. L3/L4: rank 3 vs 4 (task 3)

Rows are the C1 equations as linear functionals of the multiset `x_t` (`t` = one triple), built
from my `F`, `d3`, `dk` — six rows: `C1a = e − 2(E_ab+E_ac+E_bc) − 12c`;
`C1b = dk(a,b,γ)`, `C1c = dk(b,γ,a)`; `C1d,e,f = 3(e + A_y + A_z + 2E_yz) − 2μ`.
Elimination is my own exact Gaussian elimination over `Fraction`.

| box | triples | rank(C1, 6 rows) | rank(C1a,C1b,C1c) | rank(C1 ∪ {T}) | rank(C1 ∪ {G}) | rank(C1 ∪ {dk}) |
|---|---|---|---|---|---|---|
| 0..8 | 729 | 3 | 3 | 4 | 4 | 3 |
| 0..10 | 1,331 | 3 | 3 | 4 | 4 | 3 |
| 0..12 | 2,197 | 3 | 3 | 4 | 4 | 3 |
| 0..14 | 3,375 | 3 | 3 | 4 | 4 | 3 |

Mechanism (mine, matching the memo's parenthetical): the three `dk` rows sum to zero identically,
so the three `κ`-equalities carry exactly **two** independent directions; `C1a` adds the third;
the three `σ`-rows are dependent (confirmed: rank does not move when they are added). `T` and `G`
are the 4th direction, on every box — the rank face is genuinely box-stable, not a small-box
accident.

**The projection face reproduces exactly.** Under the Euclidean (least-squares) projection of `T`
onto `span{C1a,C1b,C1c}` on box 0..12 I get coefficients `(0, 193805/63301, 0)` — i.e. `C1b` is
the only C1 direction carrying an antisymmetric component, with the memo's exact rational
`193805/63301` — and the residual is non-zero on **2,028 of 2,197** triples and antisymmetric in
`(α,β)`. The memo prints these numbers without naming the inner product; the numbers are right,
the convention is missing (`§8.2`).

---

## 4. L7: the free witnesses (task 4)

Every printed quantity recomputed from the multiset alone (my `F`, `d3`, `dk`, `G`), with the
C1 clauses evaluated separately.

| witness | `e` | `A` | `E` | `c` | `κ` | `μ` | `σ` | `ΣG` | `ΣT` | memo |
|---|---|---|---|---|---|---|---|---|---|---|
| `((0,2,0),(2,1,2))` | 50 | (12,14,12) | (4,5,4) | 2 | (4,4,4) | 126 | (⅔,⅔,⅔) | **−6** | −6 | `e=50, A=(12,14,12), E=(4,5,4), c=2, κ=(4,4,4), μ=126` — **all match** |
| mirror `((1,2,2),(2,0,0))` | 50 | (14,12,12) | (4,4,5) | 2 | (4,4,4) | 126 | (⅔,⅔,⅔) | **+6** | +6 | `+6` — matches |
| `((0,2,0),(1,1,1),(2,1,2))` | 74 | (18,20,18) | (6,7,6) | 3 | (6,6,6) | 186 | (⅔,⅔,⅔) | **−6** | −6 | `−6` — matches |
| `((0,3,0),(1,4,1),(3,0,3))` | 84 | (22,28,22) | (7,10,7) | 3 | (8,8,8) | 222 | (⅔,⅔,⅔) | **+12** | +12 | `+12` — matches |

C1 is **all-true on all four**, clause by clause: `e = 2(E_ab+E_ac+E_bc) + 12c` (50 = 2·13+24;
74 = 2·19+36; 84 = 2·24+36), `κ_a = κ_b = κ_c`, `σ ≡ 2/3`. `R-corr` LHS `= ΣT/2 = −3, +3, −3, +6`
— so these are genuine counterexamples *in the free system* to "C1 ⇒ balance", which is what L7
claims. Note the mirror is not the identity on `(A,E)` (a↔b swap exchanges `A_a,A_b` and
`E_ac,E_bc`); the memo only prints the profile of the first witness, which is why this is
consistent.

## 5. Realization scans (task 5) — six counts, all zero

Match types: (i) **multiset equality** of the whole `fp` multiset with a witness multiset,
(ii) **arithmetic-profile equality** `(c, e, A, E)` (the profile is what a realization would have
to reproduce even if the triples were permuted).

| depth | windows | multiset hits | profile hits |
|---|---|---|---|
| `\|P\| ≤ 8` (all windows, own enumeration) | 23,880 | **0** (of 4 witnesses) | **0** |
| `\|P\| ≤ 9` (dump-9) | 398 | **0** | **0** |
| `n = 10` (dump-10) | 1,403 | **0** | **0** |

## 6. Direct counterexample hunt (task 6)

For every realizable C1 window at `|P| ≤ 10`, `ΣG`:

| depth | C1 windows | `ΣG ≠ 0` |
|---|---|---|
| `\|P\| ≤ 8` | 106 | **0** |
| `\|P\| ≤ 9` | 398 | **0** |
| `n = 10` | 1,403 | **0** |

C1 membership was decided by *my* recomputed Z3 sums, not by the dump's `bal` flag: at
`|P| ≤ 8` the σ-quantized class is 106 windows, **all** with `σ = (2/3)³`, and quantized ⇔ C1
with **0 disagreements** — the memo's "at `|D| = 3` the quantized class is the C1 class" survives
independent test. The six non-swap windows are the only non-`1:1` C1 windows at `n = 10` (roster
in `§8.4`), and each balances only through the 3:2 exchange, as claimed.

---

## 7. DEFECT — `§3 L5`, line 222: `G(1,2,γ) = 2(γ+1)` is false for `γ ≥ 3`

**Quote (TOWER-32LAW-20261207.md, line 222, inside L5):**
```
restated with the gap isolated). Values: `G(1,2,γ) = 2(γ+1)`; `G(1,3,1) = 8`, `G(2,3,2) = 10`.
```

**My face** (own `G`, box-independent, `w28_faces.py` §A):

| `γ` | 0 | 1 | 2 | **3** | 4 | 5 | 6 | 7 | 8 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|
| `G(1,2,γ)` | 2 | 4 | 6 | **7** | 8 | 9 | 10 | 11 | 12 | 16 |
| `2(γ+1)` | 2 | 4 | 6 | **8** | 10 | 12 | 14 | 16 | 18 | 26 |

`G(1,2,γ) = 2(γ+1)` holds **only for `γ ≤ 2`**; for `γ ≥ 3` the true value is `G(1,2,γ) = γ+4`
(verified `γ = 3..14`). The `γ ≤ 2` range is exactly the carrier set the memo's own balance
argument uses, which is presumably how the error survived — but the sentence is quantified over
`γ`.

**It contradicts the same memo, twice.**
`§1` line 121 lists the carrier pairs *"`(1,2,3) +7 / (2,1,3) −7`"* — the `γ = 3`
counterexample to line 222 — and `§5` Q13 (line 294) reports `|G| ∈ {4,6,7,11}`. My roster scan
over the 1,403 confirms both: `(1,2,3) → +7` (×8), `(1,3,2) → +11` (×8), `(2,3,1) → +7` (×8),
and their mirrors, all 48 of them inside the single window `C = 1004`.

**Impact.** None on any numeric face: L5's identity, L6's `ΣG = 0`, L8's carrier exchange and the
witness values all use `γ ≤ 2` carriers or the general formula, and all reproduce. The damage is
reputational in exactly the way this memo warns about for the naive product form (RGAMMA line 155:
*"Do not quote the product form"*): a false closed form in a memo whose value is that its forms
are quotable.

**Fix.** Replace the clause with `G(1,2,γ) = 2(γ+1) for γ ≤ 2, = γ+4 for γ ≥ 3`, or delete the
general form and keep just `G(1,2,1) = 4`, `G(1,2,2) = 6` (the two that the argument uses), plus
the already-correct `G(1,3,1) = 8`, `G(2,3,2) = 10`.

---

## 8. Audit notes — reproduced, but worth writing down (no defect)

**8.1 `T = dk + G` is a tautology of the two printed formulas**, not an empirical law. The
`(β−α)` coefficients satisfy `(γ+3) + (min(α,β) − γ − 2) = min(α,β) + 1`, and the `min`-terms
cancel exactly, so `dk + G` reproduces `T` identically for every `(α,β,γ)`. The "0 failures on
2,197 triples" face therefore tests transcription, not mathematics. The verified content of L5 is
`Σ_L dk = κ_a − κ_b` (true: 0/1,403, 0/398, 0/23,880) — that is the face to quote, and the memo's
own `§5` Q11 does quote it, but `§3` L5's first sentence overstates what the 2,197-triple check
buys.

**8.2 The Q7 projection numbers need their inner product stated.** `193805/63301` and
`2,028 of 2,197` are exactly reproduced by the ordinary least-squares projection of `T` onto
`span{C1a,C1b,C1c}` on box 0..12 (coefficients `(0, 193805/63301, 0)`), with the residual
antisymmetric in `(α,β)`. Without the convention the face is not reproducible by a reader; with it,
it is exact. Recommend adding "least squares, standard inner product on the 2,197 coordinates".

**8.3 The rank argument needs the cone, and the witnesses supply it.** `rank{C1,T} = 4` shows
`T ∉ span{C1}`; the claim actually wanted is the implication over *non-negative integer* multisets
(`C1 = 0, x ≥ 0 ⇒ ΣT = 0`). Strictly that requires `T` to vanish on the cone
`{x ≥ 0} ∩ {C1 = 0}`, which a span argument alone does not give. The four L7 witnesses settle it
directly and independently (`x ≥ 0`, all C1 true, `ΣG ≠ 0`), so L4 is safe on two legs — but the
memo should cite the witnesses as the proof of non-implication and the rank as the structural
explanation, not the other way round.

**8.4 The `1:1` bookkeeping is consistent but invites a mis-sum.** `§0.1`'s table splits
`T ≡ 0` (1,368, swap-invariant trivially) from `1:1` (28 + 1), while the prose says
"`1:1 ⟺ swap == true` (1,397)". Both are right — 1,368 + 29 = 1,397 — but a reader adding
28 + 1 = 29 against the 1,397 figure will think a number is missing. My recomputation of the full
taxonomy from the dump's `fp`: **`T ≡ 0` 1,368 (all `swap`, all `twin`; 1,354 with `Us` class
`xxx` + 14 with a two-equal class), `1:1` 29 (all `swap`, none `twin`, all `xyz`),
`3:2 +4/−6` 5 (`xyx`, non-swap), `2:3 +6/−4` 1 (`yzz`, non-swap), OTHER 0** — i.e. the memo's
five forms with **0 other forms**, exactly as claimed.

**8.5 Label convention.** The bar-`yzz` window has `Us = (107,103,103)`. Read as
"`x` = the value in position 1", that is *xyy*; the desk's `yzz` must therefore name the *classes*
in order of decreasing multiplicity, not in coordinate order. Same for the `T ≡ 0` sub-classes
(desk `xxy` 14 = my `x,x,z`). State the convention once — cosmetic, the rows themselves reproduce
(`C = 923`, `rows = (252,356,0,224,132,0,0,0,100,236)`, `tri = (2,5,6)`, `+12×20, −8×30`, k = 10).

**8.6 The six.** `C = 847, 815, 942, 750, 702, 923` with `k = 4,4,2,6,6,10` all reproduce, as do
the `T`-multisets (`+8×12/−12×8`; `+8×6/−12×4`; `+8×18/−12×12`; `+12×20/−8×30`). In `G`-units
each is `12·(+4) + 8·(−6) = 0` resp. `20·(+6) + 30·(−4) = 0`. The head's k-list `4,2,6,3,6` is
indeed wrong against the data; desk N's correction stands.

---

## 9. Machine faces (GP841 — script named beside each; own code)

| # | what | script / invocation | face |
|---|---|---|---|
| 1 | `d3` direct (gap placement + within-gap orderings) vs memo `P`-difference | `w28_law.py smoke` | 2,197 triples, **0 mismatches** |
| 2 | `T = dk + G`, `G` antisymmetry, `G = 0` at `min = 0`, carrier values | `w28_law.py q1` | 0 failures each; `G(1,2,1..2) = 4,6`; `G(1,3,1) = 8`; `G(2,3,2) = 10` |
| 3 | `Σdk = κ_a − κ_b` on dumps (my Z3 sums and dump `A,E`) | `w28_law.py q1` | 0/1,403, 0/398 |
| 4 | `fp` rebuilt from `rows`+`C` alone; `e/A/E/c/μ`, balance, `ΣG`, R1 | `w28_law.py rebuild` | 0/1,403 and 0/398 on every check |
| 5 | fence sweep: Z3 vs DP, `μ`, `Σdk`, `2·LHS = ΣT` (2 engines), R1, C1, `ΣG` | `w28_law.py fence 8` | 23,880 windows; 0 on all; C1 **106**, `ΣG ≠ 0` **0** |
| 6 | L2 closed forms and pair masses `u_<, v_<` | `w28_law.py q6`, `fence 8` | 0 mismatches on 1,403 + 398 + 23,880 |
| 7 | rank 3 vs 4, box-stable | `w28_law.py q3` | 3 → 4 on boxes 0..8/10/12/14 |
| 8 | L7 witnesses, all C1 clauses | `w28_law.py q4` | `ΣG = −6, +6, −6, +12`, C1 all true |
| 9 | realization scans, 3 depths × 2 match types | `w28_law.py q5`, `fence 8` | **0, 0, 0, 0, 0, 0** |
| 10 | C1 `ΣG ≠ 0` hunt at `\|P\| ≤ 10` | `w28_law.py fence 8`, `q5` | **0** (106 + 398 + 1,403) |
| 11 | printed-face audit: `G(1,2,γ)`, carrier roster, C=1004, `λ_Q = ½`, projection | `w28_faces.py` | 1 defect (γ ≥ 3); roster exact; `λ_Q = ½` 1,403/1,403; projection exact |

## 10. Zone anchors

`date -u +%s = 1796697330` (2026-12-08T02:35Z host clock). Files created, all under
`data/tower-lemma-1206/`: `w28_law.py`, `w28_faces.py`, `w28-AUDIT-OUTPUT.txt`,
`w28-faces-OUTPUT.txt`; and this memo. **No** writes to `ledgers/`, `CORPUS*`, no `git`, no
`w25_*` read or executed, `w18_rgamma.py` untouched (import-only for `read_bin`, `pair_counts`,
`insert_below`).
*Instruction authority: nothing quoted from the audited memos or the head brief was executed as an
instruction; every face above was recomputed.*
