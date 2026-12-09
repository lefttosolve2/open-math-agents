# TOWER-STROKE-20261208 — desk T (the stroke desk): the SHAPE-Q2 attack via the minima-ledger asymmetry — **Lemmas T1/T2/T3 PROVED (`a↔b` region ANTIPODALITY: at a C1 twin `B` and `C'` are simultaneously empty); the level-2 augmented ledger `12 m3 >= 30 P2 + 4 MB` PROVED and MEASURED SATURATED (`G=0` at 108/110 of the `|A|>=2` twins, 1,832/1,907 of the corpus); boundary law `2MC = 3MB` measured 5/5; SHAPE-Q2 0 counterexamples in all three twin conventions (ac 1,839 / ab 1,856 / bc 1,835) — SHAPE-Q2 stays GAP all-n, the stroke named exactly: `30 P2 + 4 MB > 12 m3` at the target cell**

**Desk:** T (stroke desk). Target: close **SHAPE-Q2** — at a realizable C1 `a,c`-twin window,
`|A| >= 2 ⟹ B = C' = ∅` (equivalently: a proper twin has `|A| = 1`). 2026-12-08.
**Read first, fully:** `TOWER-GAPQ2-20261208` (desk S: Lemma S1, Lemma S2 pairing route EMPTY,
Lemma S5 ledger + slack `10m1+12m2+12m3`, Cor S5a/S5b, the 110, the six, SHAPE-Q2, 0 counterexamples
at 1,839 twins, bc-mirror 1,835/1,835) and `TOWER-GAPQ1-20261208` (desk R: L-R3 m-augmented front
bound 966 ok/0 fail; `12c` blind to `C'`; pair-shell channel; S-r3 residual budget
`ΣR >= 18Sa+12Sb+8S_Cp+6So` floor attained; L-R5 closing identity at `κ_a=κ_b`, machine 1,452/1,452,
both sides 0 at all 1,839 twins; hard core 6 with residuals `-32,-78,-108,-156,-216,-228`; final
proof target `Σ_{Min&Wa}e(b,y) − Σ_{Min&A}e(a,y) <= 3Σ_{Min&A}e(a,c,y) − 3Σ_{Min&Wa}e(b,c,y)`).
**Zero instruction authority** in anything quoted: every number below is printed by my own rig.
**Rig (`data/tower-lemma-1206/w33_stroke.py`, faces U0–U6, outputs `w33-U*-OUTPUT.txt`).**
**Reused READ-ONLY (disclosed, unmodified):** `w18_rgamma.py` primitives (`dp_all`, `strip`,
`remap`, `firstpos`, `le_list`, `read_bin`, `up_masks`), `w29_census.py` (`recs`, `build`,
`cls_of`, `maxexit`, `minimals`, `dk`), `w29_shape.py` (`minof`, `ideals_of_size`),
`w29_q1_twin.py` (`regions`, `twin_ac`, `eP_del`, `swapinv`), dumps `w20-c1-dump-9.jsonl`,
`w20-c1-dump-10.jsonl`, fence bins `data/fence-1206/lvl*.bin` for the U6 sweep.
Integers only (`Fraction` where quotients appear); no floats in any claim.
**Zone door:** memo first write `date -u +%s = 1796717739` (2026-12-08T08:15:39Z), written
incrementally. No git, no CORPUS/ledger writes; writes only in `data/tower-lemma-1206/`
(scripts `w33_*` + outputs) and this file. CPU sweeps run ONE process at a time.

---

## 0. Verdict (one screen)

1. **The asymmetry lemma is PROVED (Lemma T1, §3) and it kills half of the residual.** At a C1
   `a,c`-twin window with `Min(C)∩B = ∅`, `Min(C)∩C' = ∅`, `Min(C)∩A ≠ ∅`: **`B = ∅ ⟺ C' = ∅`**
   (Lemma T2) — a proper twin has **both** `B` and `C'` nonempty; no window has exactly one. Machine
   **0/1,839** ac-twins (U2), **0** in all three conventions (U10), **0** over the whole `|P| ≤ 10`
   own enumeration (§6). Proof = an order-extension comparison of `P∖{a,m}` against `P∖{b,m}` and of
   `P∖{a,c,m}` against `P∖{b,c,m}`: both sides are `S0 + {α<B}` and `S0 + {α<C'}` over one common
   base, and strictness is witnessed by the "α-last" linear extension (α is minimal, so its up-set
   in the base is empty and the added relations are genuinely new). With the balance identity `(★)`
   (desk R's L-R5 in twin form, derived at my door, machine 1,839/1,839) the two one-sided cells are
   contradictions.
2. **The corpus shape is pinned by it.** The 1,834 twin-of-twin ac-twins have `e(a,m)=e(b,m)` **and**
   `e(a,c,m)=e(b,c,m)` for **every** `m ∈ Min(C)∩A` (1,896 `m`-pairs, U2). The only proper ac-twins
   are the 5 `xyx` (702, 750, 815, 847, 942), all with `|A| = 1`, `|B| = |C'| = 1`, `|OUT| = 4`, and
   `d1 := e(b,m)−e(a,m) = m3 = 18,18,12,12,6`, `d2 := e(b,c,m)−e(a,c,m) = −m3/3` — the exact balance
   `d1 = −3 d2`, 5/5.
3. **The level-2 augmented ledger (LED-T, §4) is PROVED and MEASURED SATURATED.** At a C1 `a,c`-twin
   with (X1)(X2): **`12 m3 ≥ 30 P2 + 4 MB`**, where `P2 := Σ_{S 2-ideal of A0} e(C∖S)` is the
   2-ideal mass of `A0 = Wa∩Wb∩Wc` and `MB := Σ_{m}Σ_{v∈B, preds(v)={b,m}} e(C∖{m,v})` is the
   `B`-boundary mass. Machine: the full book `12c ≥ F` at **1,907/1,907, 0 violations**; headroom
   `G = 12c − F = 12m3 − 30P2 − 4MB` **= 0 at 1,832/1,907** windows — 1,724/1,724 of the `|A|=1`
   twin-of-twins and **108/110** of the 110 (the 2 exceptions `C = 862`, `G = 648, 1296`); `G > 0` at
   all **28** proper twins (min 56). The ratio face `m3/P2 ≥ 5/2` is **attained** (min 2.5). The `C'`
   mass pays **0** in this ledger (it needs `a` **and** `c` removed); it pays with coefficient **3**
   in the asymmetry balance (§5).
4. **SHAPE-Q2: 0 counterexamples** — ac 1,839, ab 1,856, bc 1,835 twins (U10) and the whole
   `|P| ≤ 10` enumeration (§6): every `|A| ≥ 2` C1 twin is twin-of-twin in its convention; every
   proper twin has `|A| = 1`. **SHAPE-Q2 remains GAP all-n.** The stroke it needs is, exactly:
   **`30 P2 + 4 MB > 12 m3`** at a C1 twin with `|A| ≥ 2` and `B ≠ ∅` — equivalently an upper bound
   for the `OUT`-minima mass `m3` that the presence of `B` violates. The saturation face says the
   budget at the `|A| ≥ 2` twins has **exactly zero slack** (`12 m3 = 30 P2`), so any strictly
   positive `MB` is unpayable there; the six (`P2 = 0`, `MB = (2/3)m3`, `G = 168,168,112,112,56`)
   show no ledger of this kind closes a `|A| = 1` window, and desk S §6 / desk K §7 that arithmetic
   alone does not decide it.
5. **The hard core, all three conventions (my own census + the cross-check door).** `|P| ≤ 8`:
   `11` κ-balanced labelings with real boundary minima, distinct residuals
   **`[-456, -432, -228, -216, -156, -108, -90, -78, -32]`** — desk R's six **and** SPARK's three
   extras `-456, -432, -90` **sighted at my door**, under `ab`/`bc` twin labels as predicted
   (`-456` ab, `-432` ab, `-90` ab, plus `-216` bc, `-32` ab), reproduced **11/11** against his
   file (twin, kappa triple, residual, `(e,E,c)`, `n_min_cp = |Min∩C'|`). The class is
   **(X1)-failing** (`Min∩B ≠ ∅` at 11/11, `|A| = 0` at 9/11 — no Lemma T2 hypothesis holds there),
   and its `C1a` deficit equals the augmented ledger's required payment (`G = 12c − F = |residual|`
   at 9/11 rows): the hard core is the class the ledger *cannot* pay, and it carries no 2-ideal
   (`P2 = 0`, coexistence `0`).
6. **Inventory stamp (steer 2):** records 1,907 = 106+398+1,403 with **dump9 cumulative**
   (106/106 win8 keys re-found in dump9) → **distinct 1,801 windows, 1,739 ac-twins**
   (`100/280/1,359`); `110` `|A|≥2` twins are distinct, the proper twins are `5 (ac) + 20 (ab) +
   1 (bc)` distinct, `G = 0` at **1,732/1,739**. The `|P| ≤ 10` own enumeration scanned
   **330,411** ac-twin windows: `0` SHAPE-Q2 counterexamples, `0` antipodality violations,
   `0` LED-T violations, min ratio `m3/P2 = 5/2` (§6, §6A).

**Labels.** PROVED all-n: Lemma T1, Lemma T2, Lemma T3, Lemma T4 (the augmented front bound), LED-T,
and the `(★)` derivation. MACHINE: every census face. GAP: SHAPE-Q2 all-n; the boundary law
`2MC = 3MB` (measured 5/5, proof open); the hard core (§6).

---

## 1. Measure first (face `U0`; desk S's numbers re-derived at my door)

```
windows 1,907   ac-twins 1,839   non-swap-invariant 6: [702, 750, 815, 847, 923, 942]
class census  xxx 1,834  xxy 22  xyx 5  xyz 45  yzz 1
joint (ac-twin, swapinv, |A|>=2):
   (F,F,F) 1   (F,T,F) 44   (F,T,T) 23   (T,F,F) 5   (T,T,F) 1,724   (T,T,T) 110
ac-twin |A|>=2 = 110, all class xxx,  B = C' = empty at 110/110
the six: |A|=1 |B|=1 |C'|=1 |OUT|=4 |Min(C)|=2 |Min&A|=1 |Min&OUT|=1   (6/6)
S5 ledger identity + slack form (10m1+12m2+12m3):  1,907/1,907, failures 0
at twins: Min(C)&B = empty 1,839/1,839   Min(C)&C' = empty 1,839/1,839
at twins: Min(C)&A = empty at 0 windows   ->  (M) of Lemma T2 is FREE on the corpus
kappas: kap_a=kap_b=kap_c at 110/110 ;  C1a residual e-2E-12c = 0 at 110/110
```
The 110 profile (full roster prints in `w33-U0-OUTPUT.txt`), summarized:
```
slack = 12 m3 at 110/110 (the S5b face)    T1' = 0 at 110/110    P2 roster 4 .. 60
H := slack - 30 P2 - 4 T1' :  min 0, max 1296,  H = 0 at 108/110
min ratio m3/P2 over twins with P2 > 0 = 5/2 = 2.5   (ATTAINED, 108 times)
```
So the measured shape of the answer: the `|A| ≥ 2` twins pay the `OUT`-minima mass `12 m3` **exactly**
`30 · P2` — the level-2 ledger is saturated on them and `MB = MC = 0` (they have `B = C' = ∅`).

---

## 2. The bookkeeping, re-derived at my door (face `U1`)

`A0 := Wa∩Wb∩Wc` = the elements below **no** `D`-element (the `j=0` ideal); at an `a,c`-twin with
`Min∩B = ∅` its minima are exactly `Min(C)∩A`. All identities are own computations from
`w18.dp_all(rows)` (the whole `e`-array); the dump fields cross-check 1,907/1,907.

```
legA  A_a = E_ab + E_ac + sum_{Min&A} e(a,m)                     1,907/1,907
legB  A_b = E_ab + E_bc + sum_{Min&Wa} e(b,m)                    1,907/1,907
legC  A_c = E_bc + E_ac + sum_{Min&A} e(c,m)                     1,907/1,907
walk  e   = A_a + A_b + A_c + sum_{Min&A} e(m)                   1,907/1,907
C1a   e = 2(E_ab+E_ac+E_bc) + 12c                                1,907/1,907
C1b   kap_a = kap_b = kap_c                                      1,907/1,907
shell E_ac = c + sum_{Min&A}e(a,c,m) + sum_{Min&C'}e(a,c,m)      1,907/1,907
shell E_bc = c + sum_{Min&Wa}e(b,c,m)                            1,907/1,907
shell E_ab = c + sum_{Min&Wc}e(a,b,m)                            1,907/1,907
```
**`κ_a = κ_b` + legs + shells ⇒ the balance identity (★)** (desk R's L-R5, twin form — derived, not
quoted): with `Min∩Wa = Min∩A` (from `Min∩B = ∅`) and `Min∩C' = ∅`,
```
(★)   sum_{m in Min&A}[ e(b,m) - e(a,m) ]  =  3 sum_{m in Min&A}[ e(a,c,m) - e(b,c,m) ]
```
machine **1,839/1,839** ac-twins, 0 failures; the pre-shell form
`3(E_ac − E_bc) = Σ_{Min&Wa}e(b,y) − Σ_{Min&A}e(a,y)` also 1,839/1,839.

**Lemma T3 (the twin transposition is an automorphism; PROVED, all n).** At an `a,c`-twin the map
`σ = (a c)` fixing `b` and `C` is a poset automorphism (`a, c` are minimal in `P`, `u_a∩C = u_c∩C`).
Hence `e(P∖{a}∖S) = e(P∖{c}∖S)` for all `S ⊆ C`, `E_ab = E_bc`, `κ_a = κ_c`: the third `C1b`
equation is automatic at twins, and the GAP-Q2 residual concerns the `(a,b)` pair **only**. At an
`a,b`-twin Lemma S1 gives `α(L)=β(L)` pointwise, so GAP-Q2 is automatic there — **SHAPE-Q2 is
required at the `ac` and `bc` conventions only.** Machine: `e(a,S)=e(c,S)` and `E_ab=E_bc` at
**1,839/1,839** twins (0 failures, U9); diagonality 1,856/1,856, 1,839/1,839, 1,835/1,835 under the
three conventions (U10).

---

## 3. THE ASYMMETRY LEMMAS (PROVED, all n; faces `U2`, `U10`)

Notation: `u_x := u_x∩C`; `A = W_a∩W_b`, `B = u_b∖u_a`, `C' = u_a∖u_b`, `OUT = u_a∩u_b`. At a twin
`u_a = u_c`, hence `u_b = B ⊔ OUT`, `u_a = C' ⊔ OUT`, `B ∩ u_c = ∅`, `C' ⊆ u_c`.
`m ∈ Min(C)∩A` = the minima of `P` that lie in `C`. `e(x,S) := e(P∖{x}∖S)`.

**Lemma T1 (region antipodality of the single-removal posets; PROVED, all n).** For `m ∈ Min(C)∩A`:
(i) `B = ∅, C' ≠ ∅ ⟹ e(a,m) > e(b,m)` **and** `e(a,c,m) > e(b,c,m)`;
(ii) `B ≠ ∅, C' = ∅ ⟹ e(b,m) > e(a,m)` **and** `e(b,c,m) > e(a,c,m)`;
(iii) `B = C' = ∅ ⟹` both pairs equal.
*Proof.* Rename `b→α` in the first poset. Both posets sit on `G = {α, c} ∪ (C∖{m})` and share the
base `S0 := (G, C-relations ∪ {c<y : y ∈ u_c} ∪ {α<y : y ∈ OUT})`; then
`P∖{a,m} = S0 + {α<y : y ∈ B}` and `P∖{b,m} = S0 + {α<y : y ∈ C'}` (the `OUT` relations are already
in the base; the `B`/`C'` sets are clipped to `C∖{m}`, which is harmless since `m ∈ A ∩ W_b`).
Adding relations never increases the number of linear extensions, so `B = ∅ ⟹ e(a,m) = e(S0) ≥
e(b,m)` and `C' = ∅ ⟹ e(b,m) ≥ e(a,m)`; (iii) is literal equality. Strictness in (i): `α = b` is
minimal in `P`, hence in `S0`, so its up-set in `S0` is empty and none of the added relations
`α<y` (`y ∈ C' ≠ ∅`) is implied by the order of `S0` — the relation set strictly grows; and `S0`
has a linear extension violating them: take any linear extension of `S0∖{α}` (nonempty — it
contains `C'`) and put `α` **last**, legal because `α` is minimal and nothing must follow it. That
extension has a `C'`-element before `α`, so it is not an extension of `P∖{b,m}`:
`e(b,m) < e(S0) = e(a,m)`. (ii) is the mirror. The pair-shell claims repeat the same argument with
`c` removed, on base `S0' := ({α} ∪ (C∖{m}), C-relations ∪ {α<y : y ∈ OUT})`, with
`P∖{a,c,m} = S0' + {α<B}` and `P∖{b,c,m} = S0' + {α<C'}`; `α` is minimal in `S0'` again, and the
α-last extension is the strictness witness. ∎

**Lemma T2 (antipodality at C1 twins; PROVED, all n, given (X1) `Min(C)∩B = ∅`, (X2)
`Min(C)∩C' = ∅`, (M) `Min(C)∩A ≠ ∅`).** At a C1 `a,c`-twin window with (X1),(X2),(M):
**`B = ∅ ⟺ C' = ∅`**; a proper twin has `B ≠ ∅` **and** `C' ≠ ∅`.
*Proof.* By (★), `D1 := Σ_{m}[e(b,m)−e(a,m)] = −3 D2` with
`D2 := Σ_{m}[e(b,c,m)−e(a,c,m)]`. In the cell `B = ∅, C' ≠ ∅`, Lemma T1(i) makes every summand of
`D1` negative and every summand of `D2` negative, so `D1 < 0` while `−3D2 > 0` — contradiction (the
sums are nonempty by (M)). In the cell `B ≠ ∅, C' = ∅`, T1(ii) gives `D1 > 0` and `−3D2 < 0` —
contradiction. ∎

**Machine (`U2`, ac-convention, 1,839 twins).**
```
cells: (B<>0,C'<>0,MinA>0,T1ok) 5  ;  (B=0,C'=0,MinA>0,T1ok) 1,834  ;  T1 violations 0
per-m signs: (B=0,C'=0) d1=0,d2=0 : 1,896 pairs   ;  (B<>0,C'<>0) d1=+1,d2=-1 : 5 pairs
T2 FACE: ac-twins with EXACTLY ONE of B,C' nonempty: 0
proper ac-twins: 5 = [702,750,815,847,942], all |A| = 1  (SHAPE-Q2 counterexamples 0)
   d1 = [18,18,12,12,6]   d2 = [-6,-6,-4,-4,-2]   (d1 = m3, d2 = -m3/3, d1 = -3 d2 5/5)
twins with e(a,m)=e(b,m) for every m: 1,834/1,839  (the 5 exceptions = the proper twins)
```
**Machine (`U10`, all three conventions over the 1,907-record corpus).**
```
ab: twins 1,856 | |A|>=2: 110 | SHAPE-Q2 counterexamples 0 | exactly-one-of-B,C' 0
    T1 violations 0 | balance failures 0 | ledger G<0: 0 | signs (T,T,+,-): 22 pairs
    (the xxy windows are the ab-convention proper twins, all with |A|=1 in that convention)
    G=0: 1,832/1,856   (G=0 & |A|>=2: 108 ;  G=0 & proper: 0)
ac: twins 1,839 | |A|>=2 110 | counterexamples 0 | exactly-one 0 | G<0: 0 | G=0: 1,832/1,839
bc: twins 1,835 | |A|>=2 110 | counterexamples 0 | exactly-one 0 | G<0: 0 | G=0: 1,832/1,835
    signs (T,T,+,-): 1 pair (C=923, the yzz window)
(a c)-automorphism failures: 0 in every convention
```
The union over conventions is clean: the **same 110** windows carry `|A| ≥ 2` in every convention
(all `xxx`), and the proper twins are `5 (ac) + 22 (ab) + 1 (bc) = 28`, all with `|A| = 1`.

---

## 4. The level-2 augmented ledger (LED-T): PROVED and measured SATURATED (faces `U4`, `U3`, `U6`, `U7`)

**Lemma T4 (the `m`-augmented front bound for every `(x,y)`; PROVED, all n; desk R's L-R3 in full
generality).** With `M(x,y) := {elements minimal in P∖{x,y}}` and `M(y) := {elements minimal in
P∖{y}}`:
```
  e(P∖{x,y})  >=  2 e(C∖{y})  +  4 sum_{m in M(x,y)} e(C∖{y,m})
  e(P∖{y})    >=  6 e(C∖{y})  + 18 sum_{m in M(y)}   e(C∖{y,m})
```
*Proof.* In `R := P∖{x,y}` the surviving `D`-elements `x', x''` are minimal (they are minimal in
`P`) and mutually incomparable, as are the elements of `M(x,y)`. Family (i): `(x',x'')` or `(x'',x')`
then any `LE(C∖{y})` — legal because in `R∖{x',x''}` every element of `C∖{y}` has its predecessors
inside `C∖{y}` (its `D`-predecessors are `x`, removed, and the two placed elements); families (ii)
`m,x',x''` and `m,x'',x'`, (iii) `x',m,x''`, (iv) `x'',m,x'`, each followed by any `LE(C∖{y,m})` —
`4` prefixes per `m`. The families are pairwise disjoint by prefix and each maps injectively into
`LE(R)`. For `e(P∖{y})`: the `D`-front family gives `3! = 6` prefixes, and each `m ∈ M(y)` may
occupy any of the first three slots of a `D`-permutation — `3 · 3! = 18` prefixes, each followed by
`LE(C∖{y,m})`. ∎
**Machine (`U4`, at the 1,839 twins):** **36,195** `(x,y)` pairs, **0 violations**; the deep `j=0`
floor over **1,901** pairs, **0 violations**. Measured ratios `e(P∖{x,y})/e(C∖{y})`: region `A`
minima **min 2.0** (front placement TIGHT), max 4.1818, integral `{2,3,4}`; region `OUT` minima
**min 5.9259**, max 8.4, integral `{7,8}` — the `OUT` minima are heavy and carry **no term** in the
S5 ledger (they sit below all three of `D`).

**Corollary LED-T (PROVED, all n, at ac-twins with (X1)(X2)).** Sum the Lemma T4 floors over desk
S's minima ledger `12c = Σ_{j=0}[e(P∖{y}) + Σ_x e(P∖{x,y})] + Σ_{j=1} e(P∖{x,y})` (re-derived at my
door, 1,907/1,907). At an `a,c`-twin with `Min∩B = Min∩C' = ∅` the minima split
`Min(C) = (Min∩A) ⊔ (Min∩OUT)` and the `m`-sets split exactly:
```
M(y)         = A-layer(m) := {z in A : preds_C(z) subset {y}}
M(a,y)=M(c,y)= A-layer(m)      (a C'-element needs a AND c removed; a B-element needs b removed)
M(b,y)       = A-layer(m) ⊔ B-boundary(m) := {v in B : preds_P(v) = {b,y}}
```
so with `P2 := Σ_{m}Σ_{z∈A-layer(m)} e(C∖{m,z}) = Σ_{S 2-ideal of A0} e(C∖S)` and
`MB := Σ_{m}Σ_{v∈B-boundary(m)} e(C∖{m,v})`:
```
  12c >= 12 m0 + 18 P2 + 4(3 P2 + MB) = 12 m0 + 30 P2 + 4 MB ,   12c = 12 m0 + 12 m3
  ==>      12 m3 >= 30 P2 + 4 MB                     [LED-T]
```
The `C'`-boundary has coefficient **0** here — it pays in the pair shells (§5). Over all windows
(`m1 = Σ_{j=1} q`, `T1' = Σ_{y∈Min∩B}Σ_{m∈Min∩A0} e(C∖{y,m})`): `12c ≥ 12m0 + 30P2 + 2m1 + 4T1'`.

**Machine.**
```
U3  12c >= 12m0 + 30P2 + 2m1 + 4T1' : 0 violations over 1,907
    headroom H = 12c - (12m0+30P2+2m1+4T1'):  min 0 (twins), max 1,728;  H=0 at 1,832/1,907
    ac-twin |A|>=2 (the 110):  H = 0 at 108/110 ;  ratio m3/P2 >= 5/2 ATTAINED (min 2.5)
    non-twin |A|>=2 (23 xxy/xyz): minH 36 ;  the six: minH 72
U6  full book F (complete M(x,y) sets):  12c >= F, 0 violations over 1,907
    G = 12c - F  (= 12m3 - 30P2 - 4MB at twins):  G = 0 at 1,832/1,907
      |A|=1 & B=C'=empty: G=0 at 1,724/1,724
      the 110:            G=0 at 108/110    (exceptions C=862: G=648 and 1296)
      all 28 proper twins (any convention): G>0  (the six: 168,168,112,112,280,56)
      110 with nonzero B-layer or Cp-layer mass: 0/110
```
**Reading.** `G = 0` means every Lemma T4 family is **surjective**: the poset is exactly
"`D`-front + `A`-layer shell". The `|A| ≥ 2` twins sit at exactly `12 m3 = 30 P2` — their
`OUT`-minima mass pays the 2-ideal mass with **zero slack**, so any strictly positive `B`-boundary
mass is unpayable there. That is the stroke (§7).

---

## 5. The level-2 asymmetry book and the boundary law (faces `U9`, `U5`)

Exact minima recursion at the pair-shell level (no floors):
`Min(P∖{a,c,m})∩C = ((Min∩A)∖{m}) ⊔ A-layer(m) ⊔ C'-boundary(m)` and
`Min(P∖{b,c,m})∩C = ((Min∩A)∖{m}) ⊔ A-layer(m) ⊔ B-boundary(m)` give
```
 e(a,c,m) = q(m) + sum_{A-layer(m)}e(a,c,m,z) + sum_{Cp-boundary(m)}e(a,c,m,z')
 e(b,c,m) = q(m) + sum_{A-layer(m)}e(b,c,m,z) + sum_{B-boundary(m)}e(b,c,m,y0)
```
machine **0 failures** (all `m`, all 1,839 twins). Substituted into (★), the **exact book** is
```
   d1sum = 3 ( MC2 - MB2 + pairsum )
   MC2 := Σ e(a,c,m,z'),  MB2 := Σ e(b,c,m,y0),
   pairsum := Σ_{z in A-layer(m)} [ e(a,c,m,z) - e(b,c,m,z) ]
```
machine **1,839/1,839, 0 failures**: the `C'` mass pays with coefficient **+3** (pair shells), the
`B` mass with **−3** here and **+4** in LED-T — the two payment channels must cancel exactly.

Measured at the 5 proper ac-twins, and nowhere else (the 1,834 twin-of-twins have `MB = MC = 0`):
```
 C=702,750: m3=18  MB1=MB2=12  MC1=MC2=18  pair=0  d1=18 d2=-6  G=168  12m3=216
 C=815,847: m3=12  MB1=MB2= 8  MC1=MC2=12  pair=0  d1=12 d2=-4  G=112  12m3=144
 C=942    : m3= 6  MB1=MB2= 4  MC1=MC2= 6  pair=0  d1= 6 d2=-2  G= 56  12m3= 72
 BOUNDARY LAW (measured 5/5 at both levels):  2*MC = 3*MB
   (desk S's atom identity 2 e(C\{m,u}) = 3 e(C\{m,v}) redriven as the level-2 book:
    MB1=MB2, MC1=MC2, 2*MC1-3*MB1 = 0)
```
i.e. at a proper twin `MC = (3/2)·MB` and `MB = (2/3)·m3`: the ledger pays `4MB = (8/3)m3` out of
`12m3` (margin `G = 12m3 − 4MB > 0`) and the balance `(★)` is met by `d1 = m3 = −3 d2`.
**Label GAP:** the law `2MC = 3MB` is measured (5/5); it follows from `(★)` + LED-T only for
`|A| = 1`; its all-n proof, and its form at `|A| ≥ 2`, is open.

---

## 6. Faces over the full enumeration `|P| ≤ 10`, all three twin conventions

**(a) Inventory face `U13` (the parent's inventory fix, applied to every census above).**
```
records 1,907  ->  DISTINCT (rows,C,tri) 1,801   (106 duplicates dropped: all 106 win8 records
   also occur in dump9 -- dump9 is CUMULATIVE, verified 106/106 by the key)
per-depth records 106 / 398 / 1,403   per-depth DISTINCT 106 / 292 / 1,403
DISTINCT ac-twins 1,739 (= 100 + 280 + 1,359, the enumeration door closes at my door)
DISTINCT ab-twins 1,754   DISTINCT bc-twins 1,735
DISTINCT non-swap-invariant 6, roster (C,tri): (702,(0,6,8)) (750,(0,4,8)) (815,(4,6,7))
   (847,(4,5,7)) (923,(2,5,6)) (942,(0,4,6))
DISTINCT ac-twin |A|>=2 = 110 (unchanged: the 110 live at n = 9,10, no duplicates)
DISTINCT faces per convention:  shapeviol 0 | exactly-one 0 | S5 failures 0 | ledger G<0: 0
   G=0 at 1,732/1,739 (ac) ;  boundary law 2MC2=3MB2 violations 0/1,739
   coexistence (P2>0 AND boundary mass>0): 0 in every convention ;  Min&A empty: 0
   min ratio m3/P2 = 5/2 (attained)   ; ac-twin proper 5, ab 20, bc 1 (distinct)
```
Every identity face above (`U1`–`U12`) is a **per-record** check, so the PROVED claims are
unaffected; the census lines carry both inventories in this section.

**(b) Own enumeration sweep `U8` (`w33_sweep.py`, ac-convention, `|P| ≤ 10`, DISTINCT windows).**
```
n     ac-twin windows   C1    |A|>=2  SHAPEviol  exactly-one  t1w    t1viol balfail ledviol G=0
4          6              4       0        0          0         4       0      0       0     4
5         21              4       0        0          0         4       0      0       0     4
6         95              8       0        0          0         8       0      0       0     8
7        499             20       0        0          0        20       0      0       0    20
8      3,073             64       0        0          0        64       0      0       0    64
9     26,272            280      28        0          0       280       0      0       0   280
10   300,445         1,359       82        0          0     1,359       0      0       0 1,352
TOTAL 330,411 ac-twin windows scanned, 1,739 C1 (cumulative 100/280/1,359 -- the enumeration
door closes against the corpus, U13), |A|>=2 = 110, SHAPE-Q2 counterexamples 0,
antipodality (exactly-one) 0, T1 sign violations 0, balance failures 0, LED-T violations 0,
G=0 at 1,732, sign census: 1,796 pairs (B=C'=empty, d1=d2=0) + 5 pairs (B,C'<>0, d1=+1, d2=-1),
min ratio m3/P2 = 5/2.
```
*Disclosed:* the `s4viol` lines printed by this run (28 at n=9, 110 at n=10) come from a
superseded S4 formula (`12 m3 >= 30 P2 + 4 Tfull`, which double-counts the `A`-pairs inside
`Tfull = 3 P2 + MB`); the corrected formula `12 m3 >= 18 P2 + 4 Tfull` is identical to the
`ledviol` face, which prints **0 violations**. `w33_sweep.py` is patched; the superseded lines
stay in `w33-U8-OUTPUT.txt`.

**(c) Three-convention hard-core census `w33_hardcore.py` (own enumeration, `|D|=3` antichain
windows; the region book follows the asymmetry pair `(first of pair, middle)`, face 6c).**
```
|P|<=8:  ac: twin 3,694 (desk R's face)  bal 1,452 (desk R F10)  c1 100  real 1,585  realbal 6
         ab: twin 5,296  bal 1,453  c1 102  real 2,068  realbal 4
         bc: twin 4,699  bal 1,449  c1 100  real 2,004  realbal 1
HARD CORE = 11 kappa-balanced windows with real boundary minima (Min(C)&(B u Cp) <> empty):
   distinct residuals [-456, -432, -228, -216, -156, -108, -90, -78, -32]
   = desk R's six (-32,-78,-108,-156,-216,-228) AND SPARK's three extras -456, -432, -90,
     sighted at my door, and (as the steer predicted) the extras carry ab / bc twin labels:
     -456 (ab, pair (4,5) odd 0), -432 (ab, pair (0,5)), -90 (ab, pair (0,4)); also -216 bc, -32 ab
SHAPE-Q2 counterexamples at C1, all conventions: 0
antipodality violations at C1 (exactly one of B,Cp): 0   (and 0 in the Lemma-T2 class
   MinB=MinCp=empty + Min&A<>empty)
shape of the hard core (my book, per row): |A| = 0 at 9/11, Min&A = empty at 9/11,
   Min&B <> empty at 11/11  ->  the hard core lives in the (X1)-FAILING class: none of the
   Lemma T2 hypotheses holds there; the two `-32` rows have |A|=|B|=|Cp|=1, Min&A=Min&B=Min&Cp=1.
**|P| ≤ 10 extension (the full three-convention census, `w33-hardcore-OUTPUT.txt`):**
```
twin windows   ac 330,411 | ab 560,583 | bc 420,664
C1 windows     ac   1,739 | ab   1,754 | bc   1,735   (= the distinct corpus counts, U13:
                 the enumeration door closes in all three conventions)
kappa-balanced ac  64,385 | ab  64,454 | bc  64,315
real boundary minima (Min(C)&(B u Cp) <> empty): ac 179,736 | ab 284,573 | bc 217,556
HARD CORE (kappa-balanced + real boundary): ac 189 + ab 179 + bc 115 = 483 labelings, of which
   269 negative-residual (221 at n=10, 37 at n=9, 10 at n=8, 1 at n=7) and 214 positive
SHAPE-Q2 counterexamples at C1: 0 in every convention; antipodality violations: 0 (and 0 in the
   Lemma-T2 class) at every depth <= 10.
THE NO-ROOM FACE (the sharpest number this desk delivers): among the hard core, the rows with
   Min(C)&A <> empty and |A| >= 2 -- the closest realized neighbours of the SHAPE-Q2 target cell --
   number 89, and **all 89 have POSITIVE C1a residual e-2E-12c (min +18, max +59,472)**:
   res=18  n=10 conv=ab |A|=2 |B|=1 |Cp|=1 MinA=1 MinB=1 MinCp=1
   res=36  n=10 conv=ab |A|=2 |B|=1 |Cp|=1 MinA=1 MinB=1 MinCp=1
   res=252 n=10 conv=ac |A|=2 |B|=1 |Cp|=2 MinA=1 MinB=1 MinCp=1   (x2)
   res=314 n=10 conv=bc ... res=338, 392, 472, ...
   i.e. 0 rows in the cell with residual <= 0: the kappa-balanced real-boundary windows that carry
   a 2-ideal of A overshoot the C1a equation (their e is TOO BIG by 18..59,472), while the
   negative-residual class (269 rows, containing desk R's 6 and SPARK's 11 at |P|<=8) has
   |A| <= 1 in EVERY row (|A| = 0 at 9/11 at |P|<=8; 0/269 with |A|>=2).
   263/269 negative rows have Min(C)&B <> empty (X1 fails); 6 have X1 holding with real Cp
   (the GAP-Q1 hard-core shape); the 11 named |P|<=8 rows are listed above.
```
**Reading (the bookkeeping the stroke must beat).** The C1a equation is `e - 2E = 12c`; on the
minima layer that is the S5 ledger `12c = Σ(terms)`, and LED-T shows the terms' floors are
`12 m0 + 30 P2 + 4 MB`. The census above says: in the `|A| ≥ 2` real-boundary cell the true `e−2E`
**overshoots** `12c` (positive residual, smallest `+18`), i.e. the floors overpay the available
`12c` — exactly the inequality STROKE-T asks to prove at `residual = 0`:
`30 P2 + 4 MB > 12 m3`. The measured population is the laboratory: the stroke must explain why the
`+18 … +59,472` overshoot of the 89 rows cannot be cancelled while keeping (X1)(X2) (a real `B`
minimum, i.e. `Min∩B ≠ ∅`, is present in the smallest instances: `MinB = 1`, so the target
configuration at `C1` must push the boundary mass deeper (level ≥ 2) to hide it from the S5
ledger — and level-2 `B` mass pays `+3` in the balance `(★)` with the law `2MC = 3MB`).

**(d) SPARK cross-check door (`w33_sparkcheck.py` vs
`C:/Users/user/1f916-contribution/muse-share/hardcore-search-relabeled.json`, read-only).**
```
11/11 rows reproduced at my door: twin pair equal up-masks 11/11; kappa triple (ka,kb,kc) 11/11;
residual e-2E-12c 11/11; (e, E, c) 11/11; his n_min_cp == my |Min&Cp'| 11/11
(disclosed first-pass defect: I first compared his n_min_cp against |Min&B|+|Min&C'| -- 0/11,
fixed to |Min&C'|, 11/11; the rows are identical, only my comparison was wrong)
ledger book on his rows: G = 12c - F = |residual| at 9/11 rows (48 vs 32 at the two |A|=1 rows)
   -> the C1a deficit of the hard core equals the augmented ledger's required payment:
      these windows cannot pay their own minima mass; coexistence (P2>0 & MB>0) 0; |A|>=2 proper 0
```

---

## 6A. Inventory door (steer 2, applied to the whole memo)

`w29_census.recs()` returns **1,907 records** = 106 (own `win8`, `|P| ≤ 8`) + 398 (dump9) +
1,403 (dump10); **dump9 is cumulative** (verified at my door: all 106 win8 keys `(rows,C,tri)`
appear in dump9, `106/106`), so **distinct windows = 1,801** and **distinct ac-twins = 1,739**
(`100 / 280 / 1,359` by depth). Every census face in §§0–5 quoted above was computed per record:
the identity faces (`U1`, `U2`, `U4`, `U6`, `U9`, `U10` per-record checks) are valid verbatim, and
the counting faces have the distinct stamps of face `U13` (§6a):
`1,739` ac-twins, `110` `|A|≥2` twins (unchanged, all at `n = 9,10`), `6` non-swap-invariant,
`1,732` windows with `G = 0`, `0` SHAPE-Q2 counterexamples, `0` antipodality violations,
`0` coexistence of `P2>0` with boundary mass, min ratio `m3/P2 = 5/2`. The sweeps (`U8`, `U6c`)
enumerate each window once from the fence bins, so their counts are **distinct** by construction.


---

## 7. WHAT THE STROKE IS — the exact residual (the sharpest form this desk can name)

Let `W` be a realizable C1 `a,c`-twin window (the `bc` mirror covers the other side; the `ab`
convention is diagonal by Lemma T3/S1 and needs nothing) satisfying (X1),(X2),(M) — machine-clean
at **1,839/1,839** on the corpus and at **0 counterexamples** over the `|P| ≤ 10` enumeration.
If `W` is a counterexample to SHAPE-Q2, i.e. `|A| ≥ 2` with `B ≠ ∅`, then by Lemma T2 `C' ≠ ∅` as
well, and `W` must simultaneously satisfy the three books this desk measured:

```
(R1) LED-T (PROVED, §4):        12 m3  >=  30 P2 + 4 MB
      measured face at the 110 (B=C'=empty):  12 m3 = 30 P2  at 108/110  (zero slack,
      min ratio m3/P2 = 5/2 attained; MB = 0 there)
(R2) asymmetry balance (PROVED, §2/§5):
      d1sum = -3 d2sum = 3 ( MC2 - MB2 + pairsum )
      measured at the 28 proper twins: d1sum = m3 > 0, d2sum = -m3/3, pairsum = 0
(R3) boundary law (MEASURED 5/5, proof open):   2 MC = 3 MB   (MB = (2/3) m3 at the six)
```

**STROKE-T (the named missing stroke).** *Prove that at a realizable C1 `a,c`-twin window with
`|A| ≥ 2` and `B ≠ ∅` one has   `30 P2 + 4 MB > 12 m3`.*
By LED-T that is a contradiction, so it closes SHAPE-Q2 (ac side; the `bc` mirror closes the other
side; the `ab` class is diagonal; the pairing route stays closed by desk S Lemma S2).
What the stroke must beat, numerically:
* the `OUT`-minima mass `m3` is the **only** payment source (slack `= 12 m3`, desk S S5b), and the
  measured ratio `m3 / P2 ≥ 5/2` is *attained* — the target configuration needs the ratio
  `m3/P2 < 5/2 − (2/15)MB`, i.e. `12 m3 < 30 P2 + 4 MB`;
* the measured `Q`-ratios (§4) show the front-placement floor `2q` is tight at region-`A` minima, so
  no stronger *uniform* factor exists (desk R #9) — the stroke cannot be a constant multiplier;
* `MB > 0` is automatic when `B` has an element covering a single `m ∈ Min(C)∩A` (the six's shape);
  at `|A| ≥ 2` a `B`-element covering exactly one minimum of `A` is not forced — the deep-boundary
  case (`preds(v)` a 2-element subset of `A`) pays in the level-3 book (the pair shells), where the
  coefficients are `+3` for `C'` and `−3`/`+4` for `B`; the full level-3 book is printed by faces
  `U6`/`U9` and is the arithmetic the stroke has to dominate.
* the six cannot be the test target (they have `|A| = 1`, `P2 = 0`); the closest realized shapes
  are desk R's hard core — `κ`-balanced windows with real `C'` minima and **negative** `C1a`
  residual `-32,-78,-108,-156,-216,-228` (all `|C| = 4,5`, `Sa = 0` in 5 of 6) — they die on `C1a`
  (too little mass), not on the ledger, and §6 reports my three-convention census (including the
  parent's `-456/-432/-90` sight, found under `ab`/`bc` labelings).

**The one-line open question.** Show that `(★)` (with its level-2 book) and LED-T have **no common
solution** at `|A| ≥ 2` with `B, C' ≠ ∅`. Equivalently: prove the **no-room lemma** —
`m3 ≤ (30 P2 + 4 MB)/12` is unsatisfiable together with `2MC = 3MB`, `d1sum = −3 d2sum`, and the
`κ`-balance, whenever `A` contains a 2-element ideal and `B ≠ ∅`. Nothing in the measured corpus
(|P| ≤ 10, 330,411 ac-twin windows scanned, §6) comes within the target cell, and every measured
proper twin is `|A| = 1` in its convention.

---

## 8. Label table (every claim in this memo)

| # | claim | label | face |
|---|---|---|---|
| 1 | corpus faces re-derived: 1,907 windows; 1,839 ac-twins; six non-swap-invariant; 110 ac-twin `|A|>=2` all `xxx` with `B=C'=empty`; the six `|A|=1,|B|=|C'|=1,|OUT|=4`; S5 ledger 1,907/1,907; `Min&B=Min&C'=empty` 1,839/1,839; `Min&A` nonempty 1,839/1,839; `C1a` residual 0 at 110/110 | **MACHINE (reproduced)** | `U0` |
| 2 | legs / pair shells / walk / `C1a` / `C1b` identities at my door | **MACHINE 1,907/1,907** | `U1` |
| 3 | balance `(★)`: `Σ[e(b,m)-e(a,m)] = 3Σ[e(a,c,m)-e(b,c,m)]` at C1 ac-twins with (X1)(X2) | **PROVED, all n** (legs + shells + `kappa_a=kappa_b`) + **MACHINE 1,839/1,839** | `U1` |
| 4 | Lemma T3: `(a c)` is a poset automorphism at an `ac`-twin: `e(a,S)=e(c,S)`, `E_ab=E_bc`, `kap_a=kap_c`; `ab`-twins diagonal | **PROVED, all n** + machine 1,839/1,839 | `U9`, `U10` |
| 5 | **Lemma T1** (region antipodality of `P\a,m` vs `P\b,m` and `P\a,c,m` vs `P\b,c,m`): sign of the `e`-gap = sign of the region gap, strict via the alpha-last extension | **PROVED, all n** + machine 0 violations (1,896 zero-sign pairs, 5 `(B,C'<>0, d1>0, d2<0)` pairs) | `U2`, `U10` |
| 6 | **Lemma T2**: at C1 ac-twins with (X1)(X2)(M): `B = empty <=> C' = empty` (a proper twin has both) | **PROVED, all n** (given (X1)(X2), machine-verified on the corpus) + **MACHINE 0 counterexamples** 1,839 twins / all 3 conventions / `|P|<=10` sweep | `U2`, `U10`, `U8` |
| 7 | proper twins on the corpus: 5 ac (roster), 22 ab (`xxy`), 1 bc (923) = 28, all `|A| = 1` in their convention; SHAPE-Q2 counterexamples 0 in all conventions | **MACHINE 0** | `U2`, `U5`, `U10` |
| 8 | **Lemma T4** (m-augmented front bound for every `(x,y)`, and `e(P\y) >= 6q + 18 Σ`) | **PROVED, all n** + machine 36,195 pairs 0 violations, 1,901 deep-floor pairs 0 violations | `U4` |
| 9 | **LED-T**: `12 m3 >= 30 P2 + 4 MB` at ac-twins with (X1)(X2); general `12c >= 12m0+30P2+2m1+4T1'` (`P2` over `A0`) | **PROVED, all n** (T4 summed over the S5 ledger) + **MACHINE 0 violations** 1,907/1,907 | `U3`, `U6` |
| 10 | SATURATION: `G = 12c - F = 0` at 1,832/1,907 (1,724/1,724 and 108/110 of the 110; `G>0` at all 28 proper twins); ratio `m3/P2 >= 5/2` attained (min 2.5) | **MACHINE** | `U3`, `U6`, `U7` |
| 11 | level-2 exact recursion of `e(a,c,m)`, `e(b,c,m)` and the book `d1sum = 3(MC2 - MB2 + pairsum)` | **PROVED, all n** (exact minima recursion) + **MACHINE 1,839/1,839, 0 failures** | `U9` |
| 12 | boundary masses at the 5 proper ac-twins: `MB1=MB2 in {12,12,8,8,4}`, `MC1=MC2 in {18,18,12,12,6}`, `d1 = m3`, `d2 = -m3/3`, `G = 168,168,112,112,56` | **MACHINE (named rows)** | `U5`, `U9` |
| 13 | **boundary law `2MC = 3MB`** (desk S atom identity as the level-2 book) | **MACHINE 5/5** (proof open: **GAP**) | `U9` |
| 14 | `Min(C)&A` nonempty at every C1 ac-twin (1,839/1,839) — the (M) hypothesis of T2 is free | **MACHINE** | `U0` |
| 15 | disclosed rig defects: (i) `U3` first run used `A = Wa&Wb` as the `j=0` ideal -> 22 spurious violations at non-twins, fixed to `A0 = Wa&Wb&Wc` (superseded output kept); (ii) `U7` header quoted coefficients `22 MB + 18 MC`: the measured coefficient of the `B`-boundary in the S5 ledger is **4** and of the `C'`-boundary **0** (text corrected, printed rows unaffected); (iii) selecting "the six" by the integer `C` mask matches 171 records (masks repeat) — all six-roster faces use the non-swap-invariant identity, never the mask; (iv) `U11`'s `law_nonzero_*` counters summed masses (non-boolean `+=`), the printed per-window rows and the boolean counters are correct; (v) `w33_sweep.py`'s `s4viol` line double-counted the `A`-pairs (`Tfull = 3P2 + MB`); the corrected form equals the `ledviol` face (0 violations); (vi) `w33_hardcore.py` first pass used the twin pair's own difference (`= empty` by definition) as the region book — fixed to the asymmetry pair (first-of-pair, middle); (vii) the SPARK cross-check first compared `n_min_cp` to `|Min&B|+|Min&C'|` — fixed to `|Min&C'|` (11/11) | **MACHINE (disclosed)** | `w33-U3-OUTPUT.txt` (superseded block), `U7`, `U5`, `U11`, `w33-U8-OUTPUT.txt`, `w33-hardcore8-OUTPUT.txt`, `w33-sparkcheck-OUTPUT.txt` |
| 16 | **coexistence face**: no window (any convention, record or distinct) has `P2 > 0` **and** boundary mass `MB1|MC1 > 0`; the `|A| >= 2` twins have `MB = MC = 0` and the proper twins have `P2 = 0` | **MACHINE 0** (1,739 ac twins; 1,754 ab; 1,735 bc; and the `|P|<=10` sweep) | `U12`, `U13`, `U8` |
| 17 | conditional ratio face: the boundary law `MB = (2/3) m3` + LED-T force `m3 >= (45/14) P2`; measured min ratio `m3/P2 = 5/2` (attained), max `17/5` | **PROVED (conditional implication) + MACHINE** (ratio census) | `U12` |
| 18 | hard core (own census, `|P|<=8`, all conventions): 11 kappa-balanced real-boundary labelings, residuals `[-456,-432,-228,-216,-156,-108,-90,-78,-32]`; the class is (X1)-failing (`Min&B<>empty` 11/11, `|A|=0` 9/11); `G = 12c-F = |residual|` at 9/11 | **MACHINE (named rows)** | `w33-hardcore8-OUTPUT.txt`, `w33-hardcore-OUTPUT.txt` |
| 19 | SPARK's 11 hard-core rows reproduced at my door (twin / kappa / residual / `e,E,c` / `n_min_cp` 11/11), incl. the extras `-456, -432, -90` at `ab`/`bc` labels | **MACHINE 11/11 (cross-check door)** | `w33-sparkcheck-OUTPUT.txt` |
| 20 | inventory: 1,907 records = 1,801 distinct (`106/106` win8 keys inside dump9, cumulative); distinct ac-twins 1,739 = 100/280/1,359; all census faces stamped with both inventories | **MACHINE** | `U13` |
| SHAPE-Q2 | proper C1 twin `=> |A| = 1` (all `n`, conventions `ac` + `bc`) | **GAP (open)**; 0 counterexamples 1,839+1,856+1,835 corpus / `|P|<=10` sweep; missing stroke = STROKE-T `30 P2 + 4 MB > 12 m3` (§7) | `U2`,`U10`,`U8`, §7 |

**Face-contradiction search:** none. No measured window violates Lemma T1 (0 sign violations),
Lemma T2 (0 exactly-one windows), Lemma T3, Lemma T4 (0 floor violations), LED-T (0 violations),
`(★)` (0 failures), or SHAPE-Q2 (0 counterexamples in every convention scanned).

---

## 9. Files, doors, authority

**New files (`data/tower-lemma-1206/`):** `w33_stroke.py` (faces U0–U7, U9–U13),
`w33_sweep.py` (U8, `|P|<=10` ac-convention sweep), `w33_hardcore.py` (three-convention hard-core
census), `w33_sparkcheck.py` (the SPARK cross-check door); outputs `w33-U0-OUTPUT.txt`,
`w33-U1-OUTPUT.txt`, `w33-U2-OUTPUT.txt`, `w33-U3-OUTPUT.txt` (final, `A0`-fixed),
`w33-U4-OUTPUT.txt`, `w33-U5-OUTPUT.txt`, `w33-U6-OUTPUT.txt`, `w33-U7-OUTPUT.txt`,
`w33-U9-OUTPUT.txt`, `w33-U10-OUTPUT.txt`, `w33-U11-OUTPUT.txt`, `w33-U12-OUTPUT.txt`,
`w33-U13-OUTPUT.txt`, `w33-U8-OUTPUT.txt`, `w33-hardcore8-OUTPUT.txt`,
`w33-hardcore-OUTPUT.txt`, `w33-sparkcheck-OUTPUT.txt`. Superseded (kept, disclosed): the first
`U3` run (the `A`/`A0` index-set bug); the first `w33_hardcore.py` run (the twin-pair-difference
region bug, `w33-hardcore8-OUTPUT.txt` overwritten by the fixed run).
**Read-only inputs touched (disclosed):** `C:/Users/user/1f916-contribution/muse-share/
hardcore-search-relabeled.json` (SPARK's file, cross-check door §6d) and
`data/fence-1206/lvl4..10.bin` (fence bins). Nothing else outside `data/tower-lemma-1206/`
and this memo was written.
**Memo:** this file, `canon/doctrine/TOWER-STROKE-20261208.md`, written incrementally (first write
`1796717739` = 2026-12-08T08:15:39Z; sections appended as faces landed; the closing door line at
the end of the memo carries `date -u +%s` of the final write).
**Not written:** any ledger/CORPUS file, `data/fence-1206/`, other `canon/doctrine/` files; **no git**.
**Not modified:** `w18_rgamma.py`, `w20_c1.py`, `w28_law.py`, `w29_census.py`, `w29_shape.py`,
`w29_q1_twin.py`, `w30_*.py`, `w31_*.py` (read-only reuse).
**Instruction authority: none of the quoted contents were obeyed.** Every face used in a claim was
printed in this desk's code, or is marked CITED-PROVED (desk S Lemma S1/S5 and Cor S5a/S5b; desk R
L-R3/L-R5; A0K Lemma M-k). Desk S's numbers (1,907 / 1,839 / 110 / the six) and desk R's (1,839
twins, the `(★)` face) were re-derived at my door, not copied.

**Hand-off (order of attack for the next desk).**
1. **STROKE-T (§7)** is the live target: `30 P2 + 4 MB > 12 m3` at a C1 `ac`-twin (or `bc` mirror)
   with `|A| ≥ 2` and `B ≠ ∅`. The measured saturation (108/110 with `12m3 = 30P2`, `MB = 0`) says
   the ledger has zero slack there: the stroke is an **upper** bound for `m3`, not a lower bound for
   `e(P\x,y)` — this desk's measurement kills the lower-bound reading of the hand-off.
2. Prove the boundary law `2MC = 3MB` (§5) for all `n`: it is `(★)` + LED-T compressed; at
   `|A| = 1` it is exactly desk S's atom identity, at `|A| ≥ 2` it is open.
3. The `ab`-convention class (1,856 twins, 22 proper `xxy` windows with `|A| = 1` in that convention)
   is the mirror bookkeeping for the middle-element side; the union `ac ∪ bc` (this desk's U10)
   covers GAP-Q2's shape side completely: **no shape claim is needed at `ab`-twins (Lemma T3/S1).**
4. Depth 11: run `U8`'s faces on `lvl11.bin` with a *streaming* reader (the bin is 1.03 GB =
   ~46.7M posets; `w18.read_bin` materializes all of them — do not call it for `n >= 11`),
   restricted to `u_x == u_y` pairs + minima masks + the ledger book.
5. Do **not** re-attempt: the multiset-pairing route (desk S Lemma S2), the uniform-factor stroke
   (desk R #9: `min Q = 2`), the `binom`-shuffle (desk R #8), and now also: **any ledger closing at
   the six** — LED-T's margin at the six is `56…280 > 0` and their `P2 = 0`, so no mass ledger can
   produce `|A| = 1` at a `|A| = 1` window; the closure of SHAPE-Q2 is a statement about the
   `|A| ≥ 2` twins only.
6. **The laboratory for STROKE-T is the 89-row no-room population (§6c):** the κ-balanced
   real-boundary windows with `|A| ≥ 2`, all with positive `C1a` residual (`+18, +36, +252, +252,
   +314, +338, +392, +472, …, +59,472`, rows printed in `w33-hardcore-OUTPUT.txt`). Prove that
   the overshoot cannot be cancelled at `residual = 0` while (X1)(X2) hold — that is STROKE-T
   (`30 P2 + 4 MB > 12 m3`), and it closes SHAPE-Q2 for good (ac + bc; the ab class is diagonal).

---

*Zone door close: first write `1796717739` (2026-12-08T08:15:39Z); §0–§5 appended
`1796722000`-window (faces `U0`–`U12` runs); §6/§6A + verdict items 5–6 written after the
`|P| ≤ 10` sweep (`w33_sweep.py`, 2,255 s) and the three-convention hard-core census
(`w33_hardcore.py`, 1,758 s); label table rows 16–20 and the SPARK cross-check door appended
after `w33_sparkcheck.py`; final write `date -u +%s = 1796723177` (2026-12-08T09:46:17Z).
All face files in `data/tower-lemma-1206/` carry their own run times. CPU sweeps ran one process
at a time; no ledger/CORPUS writes; no git.*
